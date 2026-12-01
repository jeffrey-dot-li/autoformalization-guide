# Formalization survey: web app

A Next.js app that runs the survey skill (`../SKILL.md`) for a visitor and streams the
report to the page, plus the guide pages in `content/guide/`.

## Run locally

```bash
cd survey/web
npm install
npm run dev            # http://localhost:3000
```

Without `ANTHROPIC_API_KEY` the site is in demo mode: a survey replays the example
report in `content/examples/` and costs nothing. To run real surveys, copy
`.env.example` to `.env.local` and set the key. All other variables have defaults.

## Where things are

| Path | What |
| --- | --- |
| `../SKILL.md`, `../report-template.md` | The procedure and report format. Copied into `skill/` at build time (`scripts/copy-skill.mjs`); edit the originals. |
| `prompt/web-environment.md` | What the web agent is told on top of the skill: its tools, link format, budget. |
| `lib/agent.ts` | The tool loop: model, adaptive thinking, budget, wrap-up when time or cost runs out. |
| `lib/tools.ts` | `arxiv_source` (TeX source with line numbers), `mathlib_search` (Loogle), `github_search`, `github_file`. Web search and web fetch are server tools. |
| `lib/limits.ts` | Access code, runs per IP per day, daily and per-run spend caps, cost at list prices. |
| `lib/store.ts` | Report cache and counters: Upstash Redis if configured, else in memory. |
| `app/api/survey/route.ts` | The endpoint. Streams newline-delimited JSON events (`lib/events.ts`). |
| `content/guide/*.md` | Guide pages. A header of `key: value` lines, a `---` line, then Markdown. |
| `content/examples/*.md` | Example reports, same format. The first one is replayed in demo mode. |

## Deploy on Vercel

1. Import the repository in Vercel and set **Root Directory** to `survey/web`. Leave
   "Include files outside the root directory in the Build Step" switched on: the build
   copies `../SKILL.md`.
2. Add Upstash Redis from the Vercel Marketplace (Storage tab) and connect it to the
   project. It sets `KV_REST_API_URL` and `KV_REST_API_TOKEN`. Without it the cache,
   rate limit and spend cap do not work across requests.
3. Set `ANTHROPIC_API_KEY`, `ACCESS_CODE` and `GITHUB_TOKEN` (a fine-grained token
   with no permissions is enough for public search) under Environment Variables.
4. Deploy. Or from the command line: `npx vercel` in `survey/web`, then
   `npx vercel env add ANTHROPIC_API_KEY` and so on, then `npx vercel --prod`.

## Limits to know

- **Function duration.** `maxDuration` is 300 s, the most Vercel's Hobby plan allows.
  The agent stops searching at `SOFT_DEADLINE_SECONDS` (240 s by default) and writes
  the report. On the Pro plan both can be raised (`maxDuration` up to 800). A run that
  needs longer than that would need a background job and polling instead of one
  streaming request.
- **Closing the page does not stop a run.** The run finishes, is paid for, and its
  report is cached, so reopening the page and submitting again returns it.
- **Cache.** Reports are cached for 90 days, keyed by arXiv identifier (any version)
  or by the hash of the free text. There is no button to force a fresh run yet;
  the API accepts `"fresh": true`.
- **The guide PDF** link (`/guide.pdf`) works only where `guide/_build/main.pdf` has
  been built before `npm run build`. It is not in git, so on Vercel the link is
  broken until the PDF is committed or built there.
- **Costs** are computed from token counts at the list prices in `.env.example`, not
  read from an invoice.
