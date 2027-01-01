module

public import SymPlGH.Paper.Section14PlusDiscFold
public import SymPlGH.Paper.Section14PlusFoldLayout

/-!
# The pieces of a wrap entry of the fold (proof of Lemma 14.36, Rule 2 of the fold)

A disc obtained by (C2) is a given entry of the list of the fold, whose pieces are those of Rule 2 (`rule2Pieces`): for
every value `a` of `a_o` and every visible class `𝓗`, the member `{a_o = a}` of the first part (at the place of the key
of `a_o`, at the code of `a`), the set `R` of the disc inside at the representative station of `𝓗` (in the third part),
and the set `S` of the second part. At the layout these are the indices `labIdx`, `discIdx` and `clsIdx`
(`plusWrapPieces`); every one names an earlier member than the set `R` of the wrap (`plusWrapPieces_bounds`, the first
half of the fact `hgiven`), and the members are the sets of the layout at these places (`plusWrapPieces_rel_ao`,
`plusWrapPieces_rel_r`, `plusWrapPieces_rel_s`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Summation

attribute [local instance] Classical.propDecidable

/-- **The pieces of Rule 2 name earlier members**: when every index of `{a_o = a}`, of the sets `R` inside and of the
sets `S` is below the index `plusDiscIdx B t` of the set `R` of the entry, so is every member of every piece. -/
theorem rule2Pieces_bounds {Bij Cls : Type} [Fintype Bij] [Fintype Cls] (aoIdx : Bij → ℕ) (rIdx : Cls → ℕ)
    (sIdx : Bij → Cls → ℕ) {r : ℕ} (B t : ℕ) (hao : ∀ a, aoIdx a < plusDiscIdx (r := r) B t)
    (hr : ∀ H, rIdx H < plusDiscIdx (r := r) B t) (hs : ∀ a H, sIdx a H < plusDiscIdx (r := r) B t) :
    ∀ pc ∈ rule2Pieces aoIdx rIdx sIdx, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) B t := by
  intro pc hpc
  obtain ⟨⟨a, H⟩, -, rfl⟩ := mem_unionPieces.mp hpc
  refine ⟨rfl, fun j hj => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact hao a
  · exact hr H
  · exact hs a H

section Layout

variable {Context : Type} (Ly : PlusFoldLayout Context) {d r : ℕ} {arity : Context → ℕ}
  {dom : (x : Context) → (Fin (arity x) → Fin d) → Prop}
  {labMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}
  {clsSet : (x : Context) → Ly.ClsKey → (Fin (arity x) → Fin d) → Prop}
  {discSet : (x : Context) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop}
  {dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}

/-- **The pieces of a wrap entry at the layout**: `{a_o = a}` at the label key number `iO` at the code `codeA a`, the
set `R` of the key number `pR 𝓗` of the third part, and the key number `pS a 𝓗` of the second part. -/
def plusWrapPieces {Bij Cls : Type} [Fintype Bij] [Fintype Cls] (x : Context) (iO : ℕ) (codeA : Bij → Fin r)
    (pR : Cls → ℕ) (pS : Bij → Cls → ℕ) : List FramePiece :=
  rule2Pieces (fun a => Ly.labIdx r x iO (codeA a)) (fun H => Ly.discIdx r x (pR H))
    (fun a H => Ly.clsIdx r x (pS a H))

/-- **The members of the pieces of a wrap entry are earlier than its set `R`**: the key of `a_o` is a label key, the
keys of the second part exist, and the discs inside precede the entry `t`. -/
theorem plusWrapPieces_bounds {Bij Cls : Type} [Fintype Bij] [Fintype Cls] (hdir : Ly.nDir = r) (x : Context)
    (iO : ℕ) (hiO : iO < (Ly.labKeys x).length) (codeA : Bij → Fin r) (pR : Cls → ℕ) (pS : Bij → Cls → ℕ)
    (t : ℕ) (hR : ∀ H, pR H < t) (hS : ∀ a H, pS a H < (Ly.clsKeys x).length) :
    ∀ pc ∈ plusWrapPieces Ly x iO codeA pR pS, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) (Ly.discBase r x) t := by
  refine rule2Pieces_bounds _ _ _ _ t (fun a => ?_) (fun H => ?_) (fun a H => ?_)
  · have hv := (codeA a).isLt
    have hm : (iO + 1) * r ≤ (Ly.labKeys x).length * r := Nat.mul_le_mul_right _ hiO
    simp only [PlusFoldLayout.labIdx, PlusFoldLayout.discBase, PlusFoldLayout.clsBase, plusDiscIdx, Nat.mul_zero,
      Nat.zero_add]
    rw [Nat.add_mul] at hm
    omega
  · have hm : (pR H + 1) * (r + 1) ≤ t * (r + 1) := Nat.mul_le_mul_right _ (hR H)
    simp only [PlusFoldLayout.discIdx, plusDiscIdx, hdir]
    rw [Nat.add_mul] at hm
    omega
  · have := hS a H
    simp only [PlusFoldLayout.clsIdx, PlusFoldLayout.discBase, plusDiscIdx]
    omega

variable (r)

/-- The member `{a_o = a}`: the fibre of the map of the key of `a_o` at the code of `a`. -/
theorem plusWrapPieces_rel_ao (hr : 0 < r) (x : Context) {iO : ℕ} (hiO : iO < (Ly.labKeys x).length)
    (v : Fin r) (z : Fin (arity x) → Fin d) :
    Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.labIdx r x iO v) z ↔
      dom x z ∧ labMap x (Ly.labCode (Ly.labKeys x)[iO]) z = v := by
  rw [Ly.layoutRel_lab r hr x hiO v.isLt]
  exact and_congr_right fun _ => Fin.val_inj

/-- The member `R` of a disc inside: the set of its key. -/
theorem plusWrapPieces_rel_r (x : Context) {i : ℕ} (hi : i < (Ly.discKeys x).length)
    (z : Fin (arity x) → Fin d) :
    Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.discIdx r x i) z ↔ discSet x (Ly.discKeys x)[i] z := by
  rw [Ly.layoutRel_disc r x hi]

/-- The member `S`: the set of the key of the second part. -/
theorem plusWrapPieces_rel_s (x : Context) {i : ℕ} (hi : i < (Ly.clsKeys x).length)
    (z : Fin (arity x) → Fin d) :
    Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.clsIdx r x i) z ↔ clsSet x (Ly.clsKeys x)[i] z := by
  rw [Ly.layoutRel_cls r x hi]

end Layout

end SymPlGH.Paper.Section14Record
