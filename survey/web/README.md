# Formalization survey: web app

A Next.js app that runs the survey skill (`../SKILL.md`) for a visitor, shows its
progress and the report, and exports the result as a briefing for the agent that will do
the formalization. Plus the guide pages in `content/guide/`.

## How a survey runs

`POST /api/survey` creates a job and starts a Vercel Sandbox from a snapshot that holds
pi, Mathlib, Tau Ceti, Lean Pool, Formal Papers and Formal Conjectures. In it,
`sandbox/runner.ts` runs pi on the skill and reports back. The visitor is sent to
`/survey`, which polls `/api/jobs/<id>` and shows the report when it is written. That
address has no id, because nothing is saved yet: the browser remembers which survey it
is. **Save** stores it for good and goes to `/survey/<id>`, the only address to share.

The sandbox holds no keys, only a token for its own job. Model calls go through
`/api/llm`, which adds the OpenRouter key and enforces the per-run and daily caps;
GitHub API calls go through `/api/github`. Its network reaches only this site and the
hosts listed in `lib/sandbox.ts`.

## Where things are

| Path | What |
| --- | --- |
| `../SKILL.md`, `../report-template.md` | The procedure and report format. Copied into `skill/` by `scripts/copy-skill.mjs`; edit the originals. |
| `prompt/sandbox-environment.md` | What the agent is told on top of the skill in the sandbox. `pi-environment.md` and `web-environment.md` are for the other backends. |
| `lib/sandbox.ts`, `sandbox/runner.ts` | Starting the sandbox, and what runs in it. |
| `lib/jobs.ts`, `app/api/jobs/` | A survey's state and events, and the endpoints the sandbox and the page use. |
| `app/api/llm/`, `app/api/github/` | The model and GitHub proxies. |
| `lib/agent.ts` | Picks the backend: `sandbox`, `pi` (on this machine), `anthropic`, `openrouter` or `demo`. |
| `lib/models.ts` | The Light, Medium and Heavy levels: model, spending cap and time limit. A model that the snapshot's pi does not know also needs an entry in `sandbox/runner.ts`. |
| `app/start/` | Installation from nothing, on Windows, macOS and Linux. Follows the menus of the Lean 4, Claude Code, Codex and Antigravity extensions, so check it when they change. |
| `app/survey/`, `lib/saved.ts` | The current survey, and saved ones. |
| `lib/plan.ts` | The exported formalization plan, built from the report without a model call. A saved survey also has it at `/survey/<id>/plan.md`. |
| `lib/links.ts`, `lib/graph.ts` | GitHub links for local paths, and the dependency graph. |
| `lib/limits.ts`, `lib/store.ts` | Access code, rate limit, daily cap; Upstash Redis, or memory when it is not configured. |
| `content/` | Guide pages and example reports: `key: value` lines, a `---` line, then Markdown. |

## Run locally

```bash
cd survey/web
npm install
npm run dev            # http://localhost:3000
```

Settings go in `.env.local`; `.env.example` describes them. With no key the site is in
demo mode and replays an example. `SURVEY_AGENT=sandbox SURVEY_SANDBOX_LOCAL=1` with
`SURVEY_PUBLIC_URL` set to the local address runs the sandbox code path on this machine,
**without any isolation**, using the checkouts in `../../.lake/packages` and `.sources`
(`scripts/fetch-sources.sh`).

## Deploy on Vercel

1. Create a project and link this directory to it (`npx vercel link`). The command may
   write to `.env.local`.
2. Connect Upstash Redis from the Storage tab. It is required: jobs live there.
3. Set `OPENROUTER_API_KEY`, `GITHUB_TOKEN` (fine-grained, public repositories, no
   permissions) and `ACCESS_CODE` for Production.
4. `npm run build-snapshot`, with Vercel credentials in the environment (see the script),
   and set the `SURVEY_SNAPSHOT_ID` that it prints. Each survey
   updates the libraries when it starts (`sandbox/refresh.ts`, about 20 seconds). Run it
   again when that gets slow, or to update pi, then delete the old snapshot.
5. `npm run deploy`. It uploads this directory only, so deploy from a full checkout: the
   skill and the guide PDF are copied in first. The new version can take some seconds to
   start answering.

## Limits to know

- **Time.** 20, 30 and 40 minutes for Light, Medium and Heavy. Vercel's Hobby plan stops
  sandboxes at 45 minutes.
- **Closing the page does not stop a run.** It finishes, is paid for, and is stored.
- **What is kept.** A saved survey has no expiry, and anyone with its address can read it.
  An unsaved one can be opened for two days, in the browser that started it. Separately, a
  paper surveyed again at the same level within 90 days gets the earlier report, with its date;
  *Resurvey* (`"fresh": true` in the API) runs it again.
- **Not tested on Vercel:** the Medium and Heavy levels, and several surveys at once.
