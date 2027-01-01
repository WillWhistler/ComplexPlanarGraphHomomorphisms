module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripForm
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeTables

/-!
# The probe entries of a word subdivision, letter by letter

Lemma 14.37.

On the nested word subdivision `nestStrip W Q C` the probe entry at an output column is computed from the entries of the
child `C` by one update per letter (`stripE`). The update of the letter `a` at the port `Q` is the composite step of the
gate `gate a Q` (its local entry `gateE a Q h`) on the tensor step of the identity of the far letter (at the twist of
the child, the gates having the top label `1`) with the tensor step of the inner subdivision and the identity of the
dual letter. `stripE_spec` proves that the entry represents the probe row of the nested subdivision, under the
specifications of the gate and identity entries and the bank of the probe rows of the levels of the subdivision.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {α π : Type}

section Sel

variable (far dualL : α → Fin R.letters) (nextPort : α → π → π)

/-- **The output selected word of a word subdivision**: the far selections, the selected word of the child and the dual
selections, the dual ones listed from the outside in. -/
def stripSel : List (Σ a : Fin R.letters, Fin (R.readerCount a)) → List (Σ a : Fin R.letters, Fin (R.readerCount a)) →
    SelWord R → SelWord R
  | f :: fs, d :: ds, sC => [f] ++ (stripSel fs ds sC ++ [d])
  | _, _, sC => sC

/-- The letters of the strip selection are the output word of the word subdivision. -/
theorem letters_stripSel : ∀ (W : List α) (Q : π) (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a)))
    (sC : SelWord R) (Y : List (Fin R.letters)), fs.map Sigma.fst = W.map far → ds.map Sigma.fst = W.map dualL →
    sC.letters = Y → SelWord.letters (stripSel fs ds sC) = stripOut far dualL nextPort W Q Y
  | [], Q, [], [], sC, Y, _, _, hC => hC
  | a :: W, Q, f :: fs, d :: ds, sC, Y, hf, hd, hC => by
      simp only [List.map_cons, List.cons.injEq] at hf hd
      simp only [stripSel, stripOut, SelWord.letters, List.map_append, List.map_cons, List.map_nil, hf.1, hd.1]
      have := letters_stripSel W (nextPort a Q) fs ds sC Y hf.2 hd.2 hC
      simp only [SelWord.letters] at this
      rw [this]
  | [], _, _ :: _, _, _, _, hf, _, _ => by simp at hf
  | [], _, [], _ :: _, _, _, _, hd, _ => by simp at hd
  | _ :: _, _, [], _, _, _, hf, _, _ => by simp at hf
  | _ :: _, _, _ :: _, [], _, _, _, hd, _ => by simp at hd

/-- Every entry of the strip selection is a line letter when the far and dual letters and the inner selection are. -/
theorem isLine_stripSel {M : MoritaLines R laws} (hfar : ∀ a, M.isLine (far a)) (hdual : ∀ a, M.isLine (dualL a)) :
    ∀ (W : List α) (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (sC : SelWord R),
      fs.map Sigma.fst = W.map far → ds.map Sigma.fst = W.map dualL → (∀ s ∈ sC, M.isLine s.1) →
      ∀ s ∈ stripSel fs ds sC, M.isLine s.1
  | [], [], [], sC, _, _, hC => hC
  | a :: W, f :: fs, d :: ds, sC, hf, hd, hC => by
      simp only [List.map_cons, List.cons.injEq] at hf hd
      intro s hs
      simp only [stripSel, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | hs | hs
      · rw [hs, hf.1]; exact hfar a
      · exact isLine_stripSel hfar hdual W fs ds sC hf.2 hd.2 hC s hs
      · rw [hs, hd.1]; exact hdual a
  | [], _ :: _, _, _, hf, _, _ => by simp at hf
  | [], [], _ :: _, _, _, hd, _ => by simp at hd
  | _ :: _, [], _, _, hf, _, _ => by simp at hf
  | _ :: _, _ :: _, [], _, _, hd, _ => by simp at hd

end Sel

section Eval

variable (far dualL : α → Fin R.letters) (nextPort : α → π → π)
  (P : ProbeTables M hsize Λ val)
  (gateE : α → π → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
  (xC : Fin M.blocks → P.Entry) (tC : R.Perms)

/-- **The probe entry of a nested word subdivision** (Lemma 14.37): from the entries `xC` of the child at every column,
one update per letter from the inside out. -/
def stripE : List α → π → List (Σ a : Fin R.letters, Fin (R.readerCount a)) →
    List (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry
  | [], _, _, _, _, c => xC c
  | a :: W, Q, f :: fs, d :: ds, h, c =>
      P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂)
        (P.tensE (fun c₁ => stripE W (nextPort a Q) fs ds 1 c₁) (idE d 1 c)))
  | _ :: _, _, _, _, _, _ => none

/-- The entry of a word subdivision of `a :: W`: the gate of `a` composed with the tensor of the entry of the rest at
the next port. -/
theorem stripE_cons (a : α) (W : List α) (Q : π) (f d : Σ a : Fin R.letters, Fin (R.readerCount a))
    (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (h : R.Perms) (c : Fin M.blocks) :
    stripE nextPort P gateE idE xC tC (a :: W) Q (f :: fs) (d :: ds) h c =
      P.compE (gateE a Q h) (P.tensE (fun c₂ => idE f tC c₂)
        (P.tensE (fun c₁ => stripE nextPort P gateE idE xC tC W (nextPort a Q) fs ds 1 c₁) (idE d 1 c))) := rfl

end Eval

section Spec

variable (far dualL : α → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (gate : ∀ (a : α) (Q : π), Expr R.signature (portW Q) ([far a] ++ (portW (nextPort a Q) ++ [dualL a])))

/-- **The top label of a consistent nested subdivision is that of its child**, when the gates have the top label `1`. -/
theorem topLabel_nestStrip
    (htop : ∀ a Q (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q)), R.ConsistentNode laws (gate a Q) ℓg →
      R.topLabel (gate a Q) ℓg = 1) :
    ∀ (W : List α) (Q : π) {Y : List (Fin R.letters)} (C : Expr R.signature (portW (innerPort nextPort W Q)) Y)
      (ℓ : Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate W Q C)),
      R.ConsistentNode laws (nestStrip far dualL nextPort gate W Q C) ℓ →
      R.topLabel (nestStrip far dualL nextPort gate W Q C) ℓ = R.topLabel C (nestCLab far dualL nextPort gate W Q C ℓ)
  | [], _, _, _, _, _ => rfl
  | a :: W, Q, _, C, ℓ, hc => by
      have e0 : ℓ.1 = ℓ.2.2.1 * R.topLabel (gate a Q) ℓ.2.1 := hc.2.2
      have e1 : ℓ.2.2.1 = ℓ.2.2.2.1 * ℓ.2.2.2.2.1 := hc.2.1.2.2
      have e2 : ℓ.2.2.2.2.1 = R.topLabel (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ.2.2.2.2.2.1 *
          ℓ.2.2.2.2.2.2 := hc.2.1.2.1.2.2
      have e3 : ℓ.2.2.2.1 = 1 := hc.2.1.1
      have e4 : ℓ.2.2.2.2.2.2 = 1 := hc.2.1.2.1.2.1
      change ℓ.1 = _
      rw [e0, htop a Q _ hc.1, mul_one, e1, e3, one_mul, e2, e4, mul_one]
      exact topLabel_nestStrip htop W (nextPort a Q) C _ hc.2.1.2.1.1

variable (ML : MultLines M hsize) (P : ProbeTables M hsize Λ val)

/-- **The bank of the levels of a word subdivision** (Lemma 14.37 on the enlarged ports of Lemma 14.37): at every
level, the probe rows of the nested subdivision and of the two tensor products of its letter update lie in the lines of
the tables, at every consistent labelling whose child labels are `ℓC`, every twist, every output selected word of line
letters and every column. -/
def StripBank {Y : List (Fin R.letters)} :
    ∀ (W : List α) (Q : π) (C : Expr R.signature (portW (innerPort nextPort W Q)) Y),
    Expr.Labels R.Perms R.readerCount C → Prop
  | [], _, _, _ => True
  | a :: W, Q, C, ℓC =>
      (∀ (ℓ : Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate (a :: W) Q C)),
        R.ConsistentNode laws (nestStrip far dualL nextPort gate (a :: W) Q C) ℓ →
        nestCLab far dualL nextPort gate (a :: W) Q C ℓ = ℓC →
        (∀ (h : R.Perms) (sv : SelWord R) (ev : sv.letters = stripOut far dualL nextPort (a :: W) Q Y),
          (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
            InLinesP P.rep (ML.prow (nestStrip far dualL nextPort gate (a :: W) Q C) ℓ h sv ev c)) ∧
        (∀ (sv : SelWord R) (ev : sv.letters = stripOut far dualL nextPort (a :: W) Q Y),
          (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
            InLinesP P.rep (ML.prow (Expr.tensor (Expr.id [far a])
              (Expr.tensor (nestStrip far dualL nextPort gate W (nextPort a Q) C) (Expr.id [dualL a]))) ℓ.2.2 1 sv ev c)) ∧
        (∀ (sv : SelWord R) (ev : sv.letters = stripOut far dualL nextPort W (nextPort a Q) Y ++ [dualL a]),
          (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
            InLinesP P.rep (ML.prow (Expr.tensor (nestStrip far dualL nextPort gate W (nextPort a Q) C)
              (Expr.id [dualL a])) ℓ.2.2.2.2 1 sv ev c))) ∧
      StripBank W (nextPort a Q) C ℓC

variable (gateE : α → π → R.Perms → P.LEntry)
  (idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry)
  (xC : Fin M.blocks → P.Entry)

end Spec

end SymPlGH.Evaluation.Odd.Record
