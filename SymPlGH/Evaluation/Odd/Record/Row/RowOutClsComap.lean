module

public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitComap

/-!
# Preserved output classes of the walk read through a map of the tuples

The proof of Lemma 12.9 and Lemma 15.23 (the supports of the nodes read on the tuples of the record),
with Lemma 12.4.

The nodes reached by the walk read on tuples `z' : Z'` through a map `φ : Z' → Z` are the nodes reached on `Z` read
through `φ` (`RowVisits.exists_comap`), and their output classes on a domain `D'` of `Z'` mapped into the domain `D`
are the output classes on `Z` at the images, on `D'` (`RowVisit.outCls_comap_dom`). So when `φ` commutes with the
operation coordinatewise and `D'` is preserved, the output classes of the nodes reached on `Z'` are preserved when
those of the nodes reached on `Z` are (`RowVisit.outCls_comap_preserved`, `rowVisits_outCls_preserved_comap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section Comap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ} {H : Type}
  [Group H] {T : LiftedLetters R n H} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {S : CouponSignature n} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram} {VC : WordClasses T M} {q N N' : ℕ}
  (φ : (Fin N' → Fin q) → Fin N → Fin q) {AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H
    (T.moveSel readers hreaders)}
  {HoutL : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The output class of a node read through `φ` on a domain mapped into the domain** is the domain together with the
output class at the image of the tuple. -/
theorem RowVisit.outCls_comap_dom (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d)
    {D : (Fin N → Fin q) → Prop} {D' : (Fin N' → Fin q) → Prop} (hDD : ∀ a, D' a → D (φ a)) (col : Fin M.blocks)
    (K : Fin VC.classes) (a : Fin N' → Fin q) :
    (v.comap φ).outCls T readers hreaders code act inProgram outP ws (fun a => AL (φ a)) (fun a => HoutL (φ a)) VC D'
        col K a ↔
      D' a ∧ v.outCls T readers hreaders code act inProgram outP ws AL HoutL VC D col K (φ a) := by
  unfold RowVisit.outCls
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, hDD a h1, h2, h3⟩, fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

end Comap

end SymPlGH.Evaluation.Odd.Record
