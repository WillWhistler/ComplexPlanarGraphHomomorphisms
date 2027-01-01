module

public import SymPlGH.Evaluation.Odd.Record.LetterCableState
public import SymPlGH.Util.KernelRefl

/-!
# The single passage of a copy through a letter as the passage through the one-letter cable (Lemma 15.17)

Lemma 15.17.

A copy passing a letter and fixed by the host projection passes the one-letter cable of the host
(`pass_one_to_cable`).
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A copy passing the letter `a` through its single passage passes it through the one-letter cable.
-/
theorem pass_one_to_cable {h : List (Fin R.letters)} {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}
    (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c)) {κ : R.OMap [] h} (hκ : R.OBimod laws κ)
    (hκe : ocomp laws e κ = κ) (a : Fin R.letters)
    (hpass : ocomp laws (pass a) (otensor laws κ (oid laws [a])) = otensor laws (oid laws [a]) κ) :
    ocomp laws (letterCable laws e pass [a]) (otensor laws κ (oid laws [a])) =
      otensor laws (oid laws [a]) κ := by
  have hc := letterCable_state he hp hκ hκe [a] (fun x hx => by
    rcases List.mem_singleton.mp hx with rfl
    exact hpass)
  kernel_exact hc

end SymPlGH.Evaluation.Odd.Record.RecordDatum
