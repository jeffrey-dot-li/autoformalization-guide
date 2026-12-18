import type { Metadata } from "next";
import { publicLevels } from "@/lib/models";
import CurrentSurvey from "@/app/components/CurrentSurvey";

export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Survey" };

export default function SurveyPage() {
  return <CurrentSurvey levels={publicLevels()} needsCode={Boolean(process.env.ACCESS_CODE)} />;
}
