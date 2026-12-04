/- SPDX-License-Identifier: MIT -/
import CertBounds.Witnesses.SeedQ4N11K2

namespace CertBounds.Witnesses.Q4N11K2
open AdditiveWitness

/-- Separate raw-shape predicates allow the same checks to be replayed in small blocks. -/
def rawHeaderOK (n sS sN : ℕ) (stab norm : List String) (coords : List ℕ)
    (inv coeff : List String) : Bool :=
  let wordsOK := fun (l : List String) (r : ℕ) => l.length == r &&
    l.all (fun s => s.toList.length == n && s.toList.all (fun c => decide (c ∈ "0123456789abcdef".toList)))
  let bitsOK := fun (l : List String) (r c : ℕ) => l.length == r &&
    l.all (fun s => s.toList.length == c && s.toList.all (fun b => b == '0' || b == '1'))
  let coordsOK := fun (l : List ℕ) => l.length == sN && l.all (fun c => decide (c < 4*n))
  wordsOK stab sS && wordsOK norm sN && coordsOK coords && bitsOK inv sN sN && bitsOK coeff sS sN

def rawInfoOK (n sN t : ℕ) (e : List ℕ × List ℕ × List String) : Bool :=
  let bitsOK := fun (l : List String) (r c : ℕ) => l.length == r &&
    l.all (fun s => s.toList.length == c && s.toList.all (fun b => b == '0' || b == '1'))
  let coordsOK := fun (l : List ℕ) => l.length == sN && l.all (fun c => decide (c < 4*n))
  e.1.length == t && e.1.all (fun q => decide (q < n)) && decide (e.1.Pairwise (· < ·)) &&
    coordsOK e.2.1 && bitsOK e.2.2 sN sN

theorem rawWellFormed_split (n sS sN t : ℕ) (stab norm : List String) (coords : List ℕ)
    (inv coeff : List String) (infos : List (List ℕ × List ℕ × List String)) :
    rawWellFormed n sS sN t stab norm coords inv coeff infos =
      (rawHeaderOK n sS sN stab norm coords inv coeff && infos.all (rawInfoOK n sN t)) := rfl

end CertBounds.Witnesses.Q4N11K2
