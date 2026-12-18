import type { SourceVersion } from "@/lib/events";

const day = (iso: string) => new Date(iso).toLocaleDateString("en-GB", { day: "numeric", month: "long", year: "numeric", timeZone: "UTC" });
const time = (iso: string) => new Date(iso).toLocaleTimeString("en-GB", { hour: "2-digit", minute: "2-digit", timeZone: "UTC" });

function age(iso: string): string {
  const days = Math.floor(Date.now() / 86_400_000) - Math.floor(Date.parse(iso) / 86_400_000);
  if (days <= 0) return "today";
  if (days === 1) return "yesterday";
  return days < 60 ? `${days} days ago` : `${Math.floor(days / 30)} months ago`;
}

// When a survey was run, and how new the code was that it searched. New Lean code appears
// daily, so this comes before the report.
// `createdAt` may be a date without a time, for the example reports. Those pages are built
// once, so they do not say how long ago it was.
export default function SurveyDate({ createdAt, level, sources }: { createdAt: string; level?: string; sources?: SourceVersion[] }) {
  const timed = createdAt.includes("T");
  return (
    <div className="survey-date">
      <p className="when">
        Surveyed on <time dateTime={createdAt}>{day(createdAt)}</time>{timed && <span> ({age(createdAt)})</span>}
      </p>
      <p>
        {[timed && `${time(createdAt)} UTC`, level && `${level} investigation`].filter(Boolean).join(" · ")}. Lean code published after this date is not in the report.
      </p>
      {sources && sources.length > 0 && (
        <p>
          Newest code searched:{" "}
          {sources.map((s, i) => (
            <span key={s.repo}>
              {i > 0 && ", "}
              <a href={`https://github.com/${s.repo}/commit/${s.sha}`}>{s.name}</a> {day(s.date)}
            </span>
          ))}
          .
        </p>
      )}
    </div>
  );
}
