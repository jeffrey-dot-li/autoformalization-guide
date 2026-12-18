// Which survey /survey shows. It is kept in the browser and not in the address, since an
// address with an id looks like one that can be kept, and the survey is not saved yet.
// Each tab has its own; a new tab gets the last one started in this browser.

const KEY = "survey-current";

export function rememberSurvey(job: string): void {
  try {
    sessionStorage.setItem(KEY, job);
    localStorage.setItem(KEY, job);
  } catch {}
}

export function currentSurvey(): string | null {
  try {
    const job = sessionStorage.getItem(KEY) ?? localStorage.getItem(KEY);
    if (job) sessionStorage.setItem(KEY, job); // another tab's next survey must not replace it
    return job;
  } catch {
    return null;
  }
}

export function forgetSurvey(job: string): void {
  try {
    for (const s of [sessionStorage, localStorage]) if (s.getItem(KEY) === job) s.removeItem(KEY);
  } catch {}
}
