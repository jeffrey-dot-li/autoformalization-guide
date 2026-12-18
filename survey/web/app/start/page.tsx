import type { Metadata } from "next";
import Link from "next/link";
import AgentPicker from "@/app/components/AgentPicker";
import OsPicker from "@/app/components/OsPicker";

export const metadata: Metadata = {
  title: "Start from nothing: install Lean and formalize a paper",
  description: "From a new computer to an AI agent formalizing your paper in Lean, in about half an hour. Windows, macOS and Linux. No programming experience needed.",
};

const ext = (href: string, text: string) => (
  <a href={href} target="_blank" rel="noreferrer">
    {text}
  </a>
);

function Step({ n, title, time, children }: { n: number; title: string; time: string; children: React.ReactNode }) {
  return (
    <section className="step" id={`step-${n}`}>
      <h2>
        <span className="step-n">{n}</span> {title} <span className="step-time">{time}</span>
      </h2>
      {children}
    </section>
  );
}

export default function Start() {
  return (
    <div className="prose start">
      <h1>Start from nothing</h1>
      <p>
        These steps take you from a new computer to an AI agent formalizing your paper in Lean. They assume that you have never
        programmed, and you will not need to type any commands. Plan on about half an hour, most of it waiting for downloads; a slow
        connection takes longer.
      </p>

      <h2>What you need</h2>
      <ul>
        <li>
          A Windows, macOS or Linux computer on which you are allowed to install programs, with <strong>15 GB of free disk space</strong>.
          A computer managed by a university may block some steps.
        </li>
        <li>
          An account for <strong>one</strong> AI agent. If you already pay for one of these, use that one:
          <ul>
            <li>
              Claude Code, by Anthropic: a {ext("https://claude.com/pricing", "paid Claude plan")}, Pro or higher.
            </li>
            <li>
              Codex, by OpenAI: a {ext("https://learn.chatgpt.com/docs/pricing", "paid ChatGPT plan")}, Plus or higher.
            </li>
            <li>
              Antigravity, by Google: a personal Google account. The {ext("https://antigravity.google/docs/plans", "free plan")} is enough to
              start, but its weekly limit is lower than that of a paid plan.
            </li>
          </ul>
        </li>
        <li>The arXiv link of your paper, and the access code for this site. If you do not have a code, ask the person who sent you here.</li>
      </ul>

      <OsPicker>
        <Step n={1} title="Install VS Code" time="3 min">
          <p>VS Code is the program in which you will see the Lean files and talk to the agent.</p>
          <div data-for="windows">
            <ol>
              <li>Open {ext("https://code.visualstudio.com/Download", "the VS Code download page")} and click the large <strong>Windows</strong> button.</li>
              <li>Open the downloaded file. Accept the license and keep clicking <strong>Next</strong>, then <strong>Install</strong>. The suggested options are fine.</li>
              <li>Click <strong>Finish</strong>. VS Code opens.</li>
            </ol>
          </div>
          <div data-for="mac">
            <ol>
              <li>Open {ext("https://code.visualstudio.com/Download", "the VS Code download page")} and click the large <strong>Mac</strong> button.</li>
              <li>Open the downloaded file from your Downloads folder.</li>
              <li>
                Drag <strong>Visual Studio Code</strong> into your <strong>Applications</strong> folder, and open it from there. If the Mac asks
                whether you are sure, click <strong>Open</strong>.
              </li>
            </ol>
          </div>
          <div data-for="linux">
            <ol>
              <li>
                Open {ext("https://code.visualstudio.com/Download", "the VS Code download page")}. Choose <strong>.deb</strong> for Ubuntu, Debian or
                Mint, and <strong>.rpm</strong> for Fedora, Red Hat or openSUSE.
              </li>
              <li>Open the downloaded file with your software installer and click <strong>Install</strong>.</li>
              <li>Open <strong>Visual Studio Code</strong> from your applications.</li>
            </ol>
          </div>
          <p>If VS Code offers you a tour, a sign-in or Copilot, you can skip all of it.</p>
        </Step>

        <Step n={2} title="Install Lean" time="5 min">
          <p>Lean is the proof checker. Its VS Code extension installs everything that it needs.</p>
          <ol>
            <li>
              Click <a href="vscode:extension/leanprover.lean4">install the Lean 4 extension</a>, let your browser open VS Code, and click{" "}
              <strong>Install</strong>. If VS Code asks whether you trust the publisher, leanprover, say yes.
              <br />
              <span className="aside">
                If the link does nothing: in VS Code, click the icon with four squares on the left edge, search for <em>Lean 4</em>, and install
                the one by <em>leanprover</em>.
              </span>
            </li>
            <li>
              A page called <strong>Lean 4 Setup</strong> opens.
              <br />
              <span className="aside">
                If it does not: choose <strong>File &gt; New Text File</strong>, click the <strong>∀</strong> symbol at the top right, then{" "}
                <strong>Documentation… &gt; Show Setup Guide</strong>.
              </span>
            </li>
            <li>
              On that page, open <strong>Install Lean</strong> and click <strong>Click to install</strong>. Agree to whatever it proposes to
              install, and wait until it says that it is done.
            </li>
          </ol>
          <p data-for="windows">
            It also installs Git, which Lean uses to download libraries. Windows may ask whether the installer may make changes: click{" "}
            <strong>Yes</strong>.
          </p>
          <p data-for="mac">
            It also installs Apple&apos;s Command Line Tools, which Lean uses to download libraries. This can take several minutes with little
            sign of progress.
          </p>
          <p data-for="linux">
            It also installs Git and curl, and asks for your password to do so. This works on systems with <code>apt</code> or <code>dnf</code>{" "}
            (Ubuntu, Debian, Fedora). On others, install <code>git</code> and <code>curl</code> yourself first, then restart VS Code.
          </p>
        </Step>

        <Step n={3} title="Create your project" time="5–15 min, unattended">
          <p>
            A project is a folder for your formalization. This one includes Mathlib, the library of mathematics that your proof will build on,
            which is a large download.
          </p>
          <ol>
            <li>
              On the same setup page, open <strong>Set Up Lean 4 Project</strong> and click <strong>Create a new project using Mathlib</strong>.
            </li>
            <li>
              VS Code asks where to put the folder. Choose your home folder, and type a short name <strong>without spaces or accents</strong>,
              such as <code>MyPaper</code>. Click <strong>Create project folder</strong>.
              <br />
              <span className="aside">
                Avoid folders that are copied to the cloud, such as OneDrive, iCloud Drive or Dropbox. The project has many thousands of files.
                <span data-for="windows"> On many Windows computers, Desktop and Documents are in OneDrive.</span>
                <span data-for="mac"> On many Macs, Desktop and Documents are in iCloud Drive.</span>
              </span>
            </li>
            <li>
              Leave VS Code open while it downloads, and <strong>go on to step 4 now</strong>.
            </li>
            <li>
              When it is done, VS Code offers to open the new project. Say yes, and if it asks whether you trust the authors of the files, say
              yes: the author is you.
            </li>
          </ol>
        </Step>

        <Step n={4} title="Survey your paper, while that downloads" time="5 min">
          <p>The survey reads your paper, finds what already exists in Lean, and writes the plan that the agent will start from.</p>
          <ol>
            <li>
              Open {ext("/", "the survey page")} in a new tab, paste the arXiv link, enter the access code, and click <strong>Survey</strong>.
            </li>
            <li>
              When the report appears, read two sections. <strong>Verdict</strong> says how much work is left. <strong>What the paper
              proves</strong> should match your paper; if it does not, the plan is about the wrong theorem.
            </li>
            <li>
              If the whole paper looks like months of work, pick one theorem from it. You can paste that statement into the survey instead of the
              link.
            </li>
            <li>
              Click <strong>Save</strong>, so that you can come back to the report. You will copy the plan from it in step 6.
            </li>
          </ol>
        </Step>

        <Step n={5} title="Install the agent" time="3 min">
          <p>The agent is the AI that writes the Lean files. All three run inside VS Code; you need only one.</p>
          <p>
            First make sure that your project is open: the name of its folder is at the top of the list of files on the left. If not, choose{" "}
            <strong>File &gt; Open Folder…</strong> and select it.
          </p>
          <AgentPicker>
            <div data-agent-for="claude">
              <ol>
                <li>
                  Click <a href="vscode:extension/anthropic.claude-code">install the Claude Code extension</a>, let your browser open VS Code,
                  and click <strong>Install</strong>.
                  <br />
                  <span className="aside">
                    Or search for <em>Claude Code</em> under the four squares, and install the one by <em>Anthropic</em>.
                  </span>
                </li>
                <li>
                  In the list of files, open the folder with your project&apos;s name and click <strong>Basic.lean</strong>. Then click the
                  Claude icon, an orange starburst, at the top right.
                </li>
                <li>
                  Choose <strong>Claude.ai subscription</strong> and sign in from the browser window that opens.
                </li>
              </ol>
            </div>
            <div data-agent-for="codex">
              <ol>
                <li>
                  Click <a href="vscode:extension/openai.chatgpt">install the Codex extension</a>, let your browser open VS Code, and click{" "}
                  <strong>Install</strong>.
                  <br />
                  <span className="aside">
                    Or search for <em>Codex</em> under the four squares, and install the one by <em>OpenAI</em>.
                  </span>
                </li>
                <li>
                  Click the Codex icon.
                  <br />
                  <span className="aside">
                    If you do not see it, choose <strong>View &gt; Command Palette…</strong>, type <em>Codex: Open Codex Sidebar</em>, and press
                    Enter.
                  </span>
                </li>
                <li>Sign in with your ChatGPT account.</li>
              </ol>
            </div>
            <div data-agent-for="antigravity">
              <ol>
                <li>
                  Click <a href="vscode:extension/Google.google-antigravity">install the Google Antigravity extension</a>, let your browser open
                  VS Code, and click <strong>Install</strong>.
                  <br />
                  <span className="aside">
                    Or search for <em>Google Antigravity</em> under the four squares, and install the one by <em>Google</em>. You do not need the
                    separate Antigravity app.
                  </span>
                </li>
                <li>
                  Click the Antigravity icon on the left edge. The first time, it also downloads a program that it needs.
                </li>
                <li>Sign in with your Google account.</li>
              </ol>
            </div>
          </AgentPicker>
          <details>
            <summary>Check that Lean works (optional)</summary>
            <p>
              Open <strong>Basic.lean</strong> from the folder with your project&apos;s name, add the line <code>#eval 1 + 1</code> at the end, and click on it. After a moment, the <em>Lean InfoView</em> panel
              shows <code>2</code>. The first time can take a minute. Delete the line afterwards.
            </p>
          </details>
        </Step>

        <Step n={6} title="Give the agent the plan" time="1 min">
          <ol>
            <li>
              On the survey report, click <strong>Copy plan</strong>.
            </li>
            <li>In VS Code, click in the agent&apos;s message box, paste, and press Enter.</li>
          </ol>
          <p>
            That is all: the plan tells the agent what to do. It first checks the project and the paper, then asks you what to include before it
            writes proofs. If it asks for permission to edit files or
            run commands in your project, read the request and allow it. <strong>The formalization is now under way.</strong>
          </p>
        </Step>

        <h2>What happens next</h2>
        <p>
          Starting takes half an hour; finishing takes much longer, from hours for one lemma to weeks or more for a paper. Your part is
          mathematical:
        </p>
        <ul>
          <li>
            <strong>Answer its questions about scope</strong>, such as whether a cited theorem is proved or assumed.
          </li>
          <li>
            <strong>Read the statements.</strong> Lean checks the proofs, but only you can tell whether a definition or a theorem says what your
            paper says. Ask the agent to explain each one in ordinary mathematics.
          </li>
          <li>
            <strong>Watch for <code>sorry</code>.</strong> It marks a proof that is missing. The work is finished when none are left and no
            extra axioms are used; ask the agent to check both.
          </li>
        </ul>
        <p>
          If you reach your account&apos;s usage limit, the agent stops. When the limit resets, open the same conversation and write{" "}
          <em>continue</em>. <Link href="/guide/workflow">From a paper to checked Lean</Link> describes the rest of the work.
        </p>

        <h2>If something goes wrong</h2>
        <dl className="trouble">
          <dt>Installing Lean or creating the project fails</dt>
          <dd>
            Restart VS Code and try that step again; parts that are already installed are skipped. For a project that was only half created, use a
            new folder name.
          </dd>
          <div data-for="windows">
            <dt>
              An error that mentions <code>schannel</code> or <code>revocation</code>
            </dt>
            <dd>
              Antivirus software is interfering with the download. Turn off its <em>HTTPS scanning</em> (or <em>encrypted connection scanning</em>),
              repeat the step, and turn it on again.
            </dd>
          </div>
          <dt>The ∀ symbol or the agent&apos;s icon is missing</dt>
          <dd>The ∀ symbol and the Claude icon appear only while a file is open: click a file, such as Basic.lean, in the list on the left. If the
            icon is still missing, restart VS Code.</dd>
          <dt>Red underlines everywhere, or “unknown module prefix Mathlib”</dt>
          <dd>
            VS Code probably has the wrong folder open. Choose <strong>File &gt; Open Folder…</strong> and select the project folder itself, not a
            folder inside or above it.
          </dd>
          <dt>Lean is busy for a long time</dt>
          <dd>
            Click <strong>∀ &gt; Project Actions… &gt; Fetch Mathlib Build Cache</strong>. Without this download, your computer builds Mathlib itself,
            which takes hours.
          </dd>
          <dt>Anything else</dt>
          <dd>
            Copy the error message into the agent&apos;s message box and ask what to do; it can often repair the installation itself. The{" "}
            {ext("https://leanprover.zulipchat.com/#narrow/channel/113489-new-members", "new members channel")} of the Lean chat also welcomes
            beginners&apos; questions.
          </dd>
        </dl>

        <h2 id="other-agents">Using another agent</h2>
        <p>
          The plan is ordinary text, and works with any agent that can edit files and run commands in your project folder. A chat website is
          not enough, because it cannot run Lean on your project.
        </p>
      </OsPicker>
    </div>
  );
}
