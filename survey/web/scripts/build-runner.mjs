// Bundles sandbox/runner.ts (and the lib/ code it uses) into sandbox-dist/runner.mjs,
// the one file lib/sandbox.ts copies into each survey's sandbox.
import { build } from "esbuild";

await build({
  entryPoints: ["sandbox/runner.ts"],
  bundle: true,
  platform: "node",
  format: "esm",
  target: "node22",
  outfile: "sandbox-dist/runner.mjs",
  logLevel: "warning",
});
console.log("bundled sandbox-dist/runner.mjs");
