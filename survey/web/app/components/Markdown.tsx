import ReactMarkdown from "react-markdown";
import remarkGfm from "remark-gfm";
import remarkMath from "remark-math";
import rehypeKatex from "rehype-katex";

// A "|" inside code or math ends a table cell in Markdown. Reports often write |x| in
// tables, so there it is escaped, or written as \\vert in math.
export function tableBars(md: string): string {
  return md.replace(/^[ \t]*\|.*$/gm, (row) =>
    row.replace(/`[^`]+`|\$(?!\s)[^$]*?(?<!\s)\$(?!\d)/g, (s) => (s[0] === "`" ? s.replace(/(?<!\\)\|/g, "\\|") : s.replace(/\\\|/g, "\\Vert ").replace(/\|/g, "\\vert "))),
  );
}

// inline: one line of text with math, for a heading; no paragraph or block around it.
export default function Markdown({ children, inline }: { children: string; inline?: boolean }) {
  if (inline) {
    return (
      <ReactMarkdown remarkPlugins={[remarkMath]} rehypePlugins={[rehypeKatex]} components={{ p: ({ children }) => <>{children}</> }}>
        {children}
      </ReactMarkdown>
    );
  }
  return (
    <div className="prose">
      <ReactMarkdown
        remarkPlugins={[remarkGfm, remarkMath]}
        rehypePlugins={[rehypeKatex]}
        components={{
          a: ({ href, children }) => (
            <a href={href} target={href?.startsWith("http") ? "_blank" : undefined} rel="noreferrer">
              {children}
            </a>
          ),
          // A table cell holding only a class letter ("D", "A (partial)") gets a badge.
          td: ({ children }) => {
            const m = typeof children === "string" ? children.match(/^([ABCDE])(\s*\(.*\))?$/) : null;
            if (!m) return <td>{children}</td>;
            return (
              <td>
                <span className={`badge ${m[1].toLowerCase()}`}>{m[1]}</span>
                {m[2] && <span className="badge-note">{m[2]}</span>}
              </td>
            );
          },
          table: ({ children }) => (
            <div className="table-scroll">
              <table>{children}</table>
            </div>
          ),
        }}
      >
        {tableBars(children)}
      </ReactMarkdown>
    </div>
  );
}
