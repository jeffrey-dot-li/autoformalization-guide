import Link from "next/link";
import { list } from "@/lib/content";

export default function Examples() {
  return (
    <div className="prose">
      <h1>Example reports</h1>
      <p>Reports from earlier runs, kept so that you can see what a survey produces before running one.</p>
      <ul className="links">
        {list("examples").map((e) => (
          <li key={e.slug}>
            <Link href={`/examples/${e.slug}`}>{e.title}</Link>
            <span className="sub">{e.summary}</span>
          </li>
        ))}
      </ul>
    </div>
  );
}
