title: From a paper to checked Lean
summary: The steps of a formalization with an AI agent, and the decisions in each step that belong to the researcher.
order: 3
---
This page summarizes the workflow of the guide. The steps are not carried out once and in order: a later step often shows that an earlier one was wrong, and one returns to it.

## 1. Make an inventory of the paper

The first step produces a table with one row for each numbered definition, lemma and theorem, with the statements each depends on and whether it is in scope. The agent can draft the table, and the survey on this site produces one. The scope is the researcher's first decision. A useful rule is that a statement is in scope if the main theorem depends on it, and that everything else is cited. Every row of the draft should be read, because if the agent summarizes a statement incorrectly, the later work rests on the wrong statement.

## 2. Search before you define

For each definition and each cited result, the agent searches the libraries and reports the Lean name, its file, and any difference from the paper. A small difference can matter, for example an index that begins at a different number. For each difference the researcher decides whether to adapt the argument to the library or to write a new definition.

## 3. Write the statements first

The next step produces every definition and every theorem statement, with `sorry` in place of each proof. Lean accepts this, so the file shows the shape of the whole development before any proof exists. This is where the researcher's work matters most, because a statement can be correct Lean and still be the wrong mathematics. For each statement we ask whether the definitions match the paper, including indices; whether the hypotheses are those of the paper and no others; and whether the quantifiers are in the same order.

## 4. Test the statements

Before proving a statement, check it on small cases by computation. In the case study, such a check showed that an identity needs a condition on equal weights, and the failure of a proof led to a counterexample to a theorem of the paper.

## 5. Write the proofs

The agent writes the proofs, one lemma at a time, and Lean checks each. When a proof does not work, the cause is often the statement and not the proof.

## 6. Check the result

At the end, the development should build without warnings and without `sorry`, and it should use only the three standard axioms. Lean can print the axioms that a theorem depends on, and this check takes a minute. Nothing that the agent wrote needs to be trusted, but the statements do need to be read by a person.
