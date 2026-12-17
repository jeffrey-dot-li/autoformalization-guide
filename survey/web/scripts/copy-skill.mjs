// Copies the skill (../SKILL.md) and the report template into ./skill, so that the
// web app runs exactly the procedure that the command-line skill runs. Edit the
// files in survey/, not the copies.
import { copyFileSync, existsSync, mkdirSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const root = join(here, "..");
const out = join(root, "skill");
mkdirSync(out, { recursive: true });
for (const f of ["SKILL.md", "report-template.md"]) {
  const from = join(root, "..", f);
  // On Vercel only this directory is uploaded, with the copies made before the deploy
  // (npm run deploy; see .vercelignore).
  if (existsSync(from)) copyFileSync(from, join(out, f));
  else if (!existsSync(join(out, f))) throw new Error(`${f} is neither in survey/ nor in skill/`);
}
console.log("SKILL.md and report-template.md are in skill/");

// The guide's PDF, if it has been built (make -C guide). Served at /guide.pdf.
const pdf = join(root, "..", "..", "guide", "_build", "main.pdf");
if (existsSync(pdf)) {
  mkdirSync(join(root, "public"), { recursive: true });
  copyFileSync(pdf, join(root, "public", "guide.pdf"));
  console.log("copied the guide PDF into public/");
}
