title: Reading a survey report
summary: What the classes mean, why cited results count, and which parts of a report to check first.
order: 1
---
A survey report answers one question about a paper: how much of what it needs already exists in Lean. It does not try to prove anything, and it does not decide what you should formalize. It lists what is there, what is not, and what the remaining work depends on.

The report has one row for each numbered definition, lemma and theorem that the main results depend on. This includes the results that the paper cites and does not prove. A cited theorem is free on paper, but in Lean it has to come from somewhere: a library proves it, someone formalizes it, or the formalization assumes it as a hypothesis. Each of the three choices has a cost, and the report counts it.

## The five classes

Each row is given a class. **A** means the statement is in Mathlib, the main library of mathematics for Lean, and the report links the declaration and the line. **B** means it is in one of the core libraries outside Mathlib: Tau Ceti, Lean Pool, Formal Papers or the Palomar registry. **C** means it is in Lean somewhere else, usually a project on GitHub or an open pull request to Mathlib; nobody maintains or reviews most of these, so a C is a lead to check rather than a library to depend on. A B or C result depends on a specific version of Mathlib and may contain gaps marked `sorry` or results assumed as axioms; the report records both, because a result that does not build with the current Mathlib is a lead, not something you can use. **D** means it exists only in another proof assistant, such as Isabelle or Coq, which helps with the proof but has to be redone. **E** means that it was not found.

An **E** is only as reliable as the search behind it. The search log at the end of every report says where the agent looked and which searches did not finish, for example because GitHub stopped answering. An **E** next to an unfinished search means "not known", not "not there".

## Whether a statement can be written down

The report also asks of each cited result whether it can be stated in Lean at all. There are three answers. A statement about integer polynomials and their Mahler measure *can be stated today*, because every object in it exists. A statement in category theory usually *needs a few definitions first*, at a moderate cost. A statement about the Thurston norm of a 3-manifold or about Teichmüller space *needs a whole theory built first*. These answers are about writing the statement and not about proving it: a result that was not found anywhere (**E**) may still be one that can be stated today.

This matters most when you plan to assume a cited result rather than prove it. Assuming a theorem saves its proof, but not the definitions in its statement. For a geometric paper the definitions are often most of the work. One can replace the missing objects by an abstract interface, a list of properties that they are assumed to have, but then the formal theorem is about the interface and not about the objects of the paper, and it can be true for the trivial reason that nothing satisfies the interface.

## The estimate

The report gives a range of lines of Lean and days of work for a researcher with an AI agent, split by scope when the paper has parts of very different difficulty. The range is extrapolated from very few finished formalizations (one, at the time of writing), and it should be read as an order of magnitude. The rows that the report calls drivers and risks are more useful than the numbers. They say where the work is.

## What to check first

Read the summary of each main result in section 1 of the report against the paper. If the agent has misread a statement, everything after it is about the wrong statement. Then open two or three links in the table. Every claim in a report has a link so that this takes a minute.

## Handing the survey to another agent

If the amount of work looks reasonable, *Copy plan* gives a text to paste into the AI agent that will do the formalization (*Download plan* gives the same as a file), usually a stronger model than the one that ran the survey. The plan sorts the rows into what was found and what was not, includes the full report, and tells the agent to treat all of it as a starting point: it may choose another proof, and it should check the statements and the expensive "not found" rows before it builds on them. It should also ask you about the decisions in section 5, so it helps to read those first.
