import type { NextConfig } from "next";

const config: NextConfig = {
  // The survey route reads the skill and the markdown content from disk at run time.
  // Listing them here makes Vercel include them in the function bundle.
  // The desktop backend's checkouts and workspaces never belong in a function.
  outputFileTracingExcludes: { "/*": ["./.sources/**", "./.workspace/**"] },
  outputFileTracingIncludes: {
    "/api/survey": ["./skill/**", "./prompt/**", "./sandbox-dist/**"],
    "/guide/[slug]": ["./content/guide/**"],
    "/examples/[slug]": ["./content/examples/**"],
  },
};

export default config;
