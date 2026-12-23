The conversation was just compacted. The summary is not a substitute for the project files.
Before any other tool call or reply, do the following.

1. Use the Read tool on all three files, even if the summary says they were read:
   - `assistants.md`
   - `.claude/memory/MEMORY.md`
   - `.claude/memory/proof-strategies.md`
2. If the work is on a case study, read the `HANDOFF.md` or `README.md` in its directory.

Standing rules from the user:

- Edit files with `Edit` and `Write`. Do not use `sed`, `awk` or Python scripts to edit Lean files
  or prose. Get Lean feedback from `lean_diagnostic_messages`. Run `lake build` after import
  changes and as the final check.
- Commit only when asked.
- Subagents only for self-contained proofs whose statement and definitions are final. Never for
  definitions, or for proofs that will be extended. One attempt, then take over. The only model
  is DeepSeek V4.1 Flash 1214, through `pi`.
- When the user makes a decision or a milestone is reached, record it with the reasons in
  `HANDOFF.md` at that time, not at the end.

If the summary is unclear about a detail, look it up in the transcript whose path the summary
gives. Do not guess. If the user's next message is ambiguous, check it against their last few
messages.
