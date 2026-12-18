// Builds the snapshot that every survey sandbox starts from, and prints its id (set it
// as SURVEY_SNAPSHOT_ID). Run it again to refresh the checkouts; then update the
// variable and redeploy.
//
//   node scripts/build-snapshot.mjs
//
// Needs Vercel credentials: VERCEL_TOKEN, VERCEL_TEAM_ID and VERCEL_PROJECT_ID, or
// VERCEL_OIDC_TOKEN from `vercel env pull`. The snapshot holds:
//   /opt/survey/sources/   mathlib, TauCeti, lean-pool, formal-conjectures,
//                          formal-papers (shallow clones), and the formal-papers-<period>
//                          repositories (blobless, only formalization.yaml and README.md
//                          checked out; other files are fetched on demand with git show)
//   pi, git, ripgrep, jq, pdftotext (for papers that are only PDFs)
import { Sandbox } from "@vercel/sandbox";

const PI_VERSION = "1.8.0";
const REPOS = [
  ["mathlib", "leanprover-community/mathlib4"],
  ["TauCeti", "TauCetiProject/TauCeti"],
  ["lean-pool", "LeanPool/lean-pool"],
  ["formal-conjectures", "google-deepmind/formal-conjectures"],
  ["formal-papers", "google-deepmind/formal-papers"],
];

// The formal-papers-<period> repositories, from GitHub's API.
async function periodRepos() {
  const names = [];
  for (let page = 1; ; page++) {
    const res = await fetch(`https://api.github.com/orgs/google-deepmind/repos?per_page=100&page=${page}`, {
      headers: { "User-Agent": "formalization-survey", ...(process.env.GITHUB_TOKEN ? { Authorization: `Bearer ${process.env.GITHUB_TOKEN}` } : {}) },
    });
    if (!res.ok) throw new Error(`GitHub: ${res.status}`);
    const batch = await res.json();
    names.push(...batch.map((r) => r.name).filter((n) => n.startsWith("formal-papers-")));
    if (batch.length < 100) return names.sort();
  }
}

const periods = await periodRepos();
console.log(`${periods.length} formal-papers period repositories`);

const sandbox = await Sandbox.create({ resources: { vcpus: 4 }, timeout: 40 * 60_000, persistent: false });
console.log(`sandbox ${sandbox.name}`);

async function sh(script, opts = {}) {
  const cmd = await sandbox.runCommand({ cmd: "bash", args: ["-euo", "pipefail", "-c", script], ...opts });
  const out = (await cmd.stdout()) + (await cmd.stderr());
  if (cmd.exitCode !== 0) throw new Error(`failed (${cmd.exitCode}): ${script}\n${out}`);
  return out.trim();
}

try {
  console.log(await sh("cat /etc/os-release | head -2; id; node --version"));
  await sh(
    `if command -v apt-get >/dev/null; then
       export DEBIAN_FRONTEND=noninteractive; apt-get update -q; apt-get install -y -q git ripgrep jq curl file unzip poppler-utils ca-certificates
     else
       dnf install -y -q git ripgrep jq curl file unzip poppler-utils
     fi`,
    { sudo: true },
  );
  await sh(`npm install -g --ignore-scripts @earendil-works/pi-coding-agent@${PI_VERSION}`, { sudo: true });
  // The default user, who runs the survey, owns /opt/survey.
  const me = await sh("id -un");
  await sh(`mkdir -p /opt/survey/sources && chown -R ${me} /opt/survey`, { sudo: true });

  for (const [dir, repo] of REPOS) {
    await sh(`cd /opt/survey/sources && git clone --quiet --depth 1 https://github.com/${repo} ${dir}`);
    console.log(`${dir} ${await sh(`git -C /opt/survey/sources/${dir} rev-parse --short HEAD`)}`);
  }
  for (const repo of periods) {
    await sh(`cd /opt/survey/sources && git clone --quiet --depth 1 --filter=blob:none --no-checkout https://github.com/google-deepmind/${repo}
      git -C ${repo} sparse-checkout set --no-cone formalization.yaml README.md
      git -C ${repo} checkout --quiet`);
  }
  console.log(await sh("du -sh /opt/survey/sources; pi --version; rg --version | head -1; jq --version; git --version"));

  // Snapshots expire after 30 days unless told otherwise.
  const snapshot = await sandbox.snapshot({ expiration: 0 });
  console.log(`\nSURVEY_SNAPSHOT_ID=${snapshot.snapshotId}`);
} catch (e) {
  await sandbox.stop().catch(() => {});
  throw e;
}
