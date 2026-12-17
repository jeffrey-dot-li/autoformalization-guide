import ReactMarkdown from "react-markdown";
import remarkGfm from "remark-gfm";
import remarkMath from "remark-math";
import rehypeKatex from "rehype-katex";

export default function Markdown({ children }: { children: string }) {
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
        {children}
      </ReactMarkdown>
    </div>
  );
}
