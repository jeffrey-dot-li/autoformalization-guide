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
  copyFileSync(join(root, "..", f), join(out, f));
}
console.log("copied SKILL.md and report-template.md into skill/");

// The guide's PDF, if it has been built (make -C guide). Served at /guide.pdf.
const pdf = join(root, "..", "..", "guide", "_build", "main.pdf");
if (existsSync(pdf)) {
  mkdirSync(join(root, "public"), { recursive: true });
  copyFileSync(pdf, join(root, "public", "guide.pdf"));
  console.log("copied the guide PDF into public/");
}
