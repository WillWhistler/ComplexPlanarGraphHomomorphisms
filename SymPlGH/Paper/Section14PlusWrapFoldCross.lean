module

public import SymPlGH.Paper.Section14PlusWrapFoldTab

/-!
# The direction and top label of a crossing wrap

A table step may change the top label. The local map may depend on the incoming
top, and its row identity is only required up to a nonzero scalar. A crossing at
the inside boundary can have its own step even for a word of length zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)

section Actions

variable {K V P : Type} [Field K] [AddCommGroup V] [Module K V]
  {nD r' : ℕ} (hD : nD ≤ r') (dir : Fin r' → V) (top : Fin r' → P)

/-- The two value clauses of the choice hypothesis for one entry. -/
def WrapCodeAct (K : Type) [Field K] [Module K V] (f : Fin nD → Fin nD) (vw vi : V) (kw ki : P) : Prop :=
  ∃ Ω : V →ₗ[K] V,
    (∃ a : K, a ≠ 0 ∧ vw = a • Ω vi) ∧
    ∀ e : Fin nD, (∃ a : K, a ≠ 0 ∧ vi = a • dir (Fin.castLE hD e)) →
      top (Fin.castLE hD e) = ki →
      dir (Fin.castLE hD (f e)) = lineDir K (Ω (dir (Fin.castLE hD e))) ∧
        top (Fin.castLE hD (f e)) = kw

attribute [local instance] Classical.propDecidable

/-- Encode a crossing at its finite boundary data. Off the represented directions
the result can be chosen arbitrarily. -/
def wrapCrossStep (Ω : P → V →ₗ[K] V) (move : P → P) (e : Fin nD) : Fin nD :=
  let g := top (Fin.castLE hD e)
  if h : ∃ j : Fin nD, dir (Fin.castLE hD j) = lineDir K (Ω g (dir (Fin.castLE hD e))) ∧
      top (Fin.castLE hD j) = move g then h.choose else e

/-- Only the output at the actual row needs to have a code. -/
theorem wrapCrossStep_act (Ω : P → V →ₗ[K] V) (move : P → P)
    {vw vi : V} {kw ki : P} (hrow : ∃ a : K, a ≠ 0 ∧ vw = a • Ω ki vi)
    (htop : move ki = kw)
    (hcode : ∃ j : Fin nD, dir (Fin.castLE hD j) = lineDir K vw ∧ top (Fin.castLE hD j) = kw) :
    WrapCodeAct hD dir top K (wrapCrossStep hD dir top Ω move) vw vi kw ki := by
  refine ⟨Ω ki, hrow, ?_⟩
  rintro e ⟨b, hb, hvi⟩ ht
  obtain ⟨a, ha, hw⟩ := hrow
  have he : lineDir K vw = lineDir K (Ω ki (dir (Fin.castLE hD e))) := by
    rw [hw, hvi, map_smul, lineDir_smul ha, lineDir_smul hb]
  rw [he] at hcode
  unfold wrapCrossStep
  simp only [ht, htop]
  rw [dite_eq_left hcode]
  exact hcode.choose_spec

variable {hD dir top}

/-- A nonzero output of a step has nonzero input. -/
theorem WrapCodeAct.input_ne {f : Fin nD → Fin nD} {vw vi : V} {kw ki : P}
    (h : WrapCodeAct hD dir top K f vw vi kw ki) (hw : vw ≠ 0) : vi ≠ 0 := by
  obtain ⟨Ω, ⟨a, -, hv⟩, -⟩ := h
  intro hi
  exact hw (by rw [hv, hi, map_zero, smul_zero])

/-- Composition of crossing steps. The nonzero outer row makes the intermediate
direction usable by the next step. -/
theorem WrapCodeAct.comp {f g : Fin nD → Fin nD} {vw vm vi : V} {kw km ki : P}
    (h : WrapCodeAct hD dir top K f vw vm kw km)
    (h' : WrapCodeAct hD dir top K g vm vi km ki) (hw : vw ≠ 0) :
    WrapCodeAct hD dir top K (f ∘ g) vw vi kw ki := by
  have hm := h.input_ne hw
  obtain ⟨F, ⟨a, ha, ha'⟩, hf⟩ := h
  obtain ⟨G, hG, hg⟩ := h'
  have hg' := plusWrap_hact_of_dirs hD dir top G g vm vi km ki hG hm hg
  obtain ⟨b, hb, hb'⟩ := hG
  refine ⟨F.comp G, ⟨a*b, mul_ne_zero ha hb, ?_⟩, ?_⟩
  · rw [ha', hb', map_smul, smul_smul, LinearMap.comp_apply]
  · intro e he ht
    obtain ⟨he', ht'⟩ := hg' e he ht
    obtain ⟨hd, htop⟩ := hf (g e) he' ht'
    refine ⟨?_, htop⟩
    rw [Function.comp_apply, hd, (hg e he ht).1, lineDir_map_lineDir, LinearMap.comp_apply]

/-- The empty string with an identity crossing. -/
theorem WrapCodeAct.identity (hcan : ∀ e : Fin nD, lineDir K (dir (Fin.castLE hD e)) = dir (Fin.castLE hD e))
    (v : V) (k : P) : WrapCodeAct hD dir top K id v v k k := by
  refine ⟨LinearMap.id, ⟨1, one_ne_zero, by rw [one_smul]; rfl⟩, ?_⟩
  intro e _ ht
  exact ⟨(hcan e).symm, ht⟩

end Actions

section Thread

variable {K V P A S : Type} [Field K] [AddCommGroup V] [Module K V]
  {nD r' : ℕ} (hD : nD ≤ r') (dir : Fin r' → V) (top : Fin r' → P)
  (next : A → S → S) (step : A → S → Fin nD → Fin nD) (last : S → Fin nD → Fin nD)

/-- A sequence of row identities, with a separate map at the inside boundary.
The list starts at the outside. -/
inductive WrapCrossActs (K : Type) [Field K] [Module K V] (vi : V) (ki : P) :
    List A → S → V → P → Prop where
  | nil {s : S} {v : V} {k : P} (h : WrapCodeAct hD dir top K (last s) v vi k ki) :
      WrapCrossActs K vi ki [] s v k
  | cons {a : A} {l : List A} {s : S} {v w : V} {k g : P}
      (h : WrapCodeAct hD dir top K (step a s) v w k g)
      (hs : WrapCrossActs K vi ki l (next a s) w g) :
      WrapCrossActs K vi ki (a :: l) s v k

variable {hD dir top next step last}

/-- Apply the local identities from the inside out. -/
theorem WrapCrossActs.run {vi vw : V} {ki kw : P} {l : List A} {s : S}
    (h : WrapCrossActs hD dir top next step last K vi ki l s vw kw) (hw : vw ≠ 0) :
    WrapCodeAct hD dir top K (threadRun next step l s ∘ last (threadNext next l s)) vw vi kw ki := by
  induction h with
  | nil h => exact h
  | cons h hs ih => exact h.comp (ih (h.input_ne hw)) hw

end Thread


end SymPlGH.Paper.Section14Record
