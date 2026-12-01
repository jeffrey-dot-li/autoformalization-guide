import type { NextConfig } from "next";

const config: NextConfig = {
  // The survey route reads the skill and the markdown content from disk at run time.
  // Listing them here makes Vercel include them in the function bundle.
  outputFileTracingIncludes: {
    "/api/survey": ["./skill/**", "./prompt/**"],
    "/guide/[slug]": ["./content/guide/**"],
    "/examples/[slug]": ["./content/examples/**"],
  },
};

export default config;
