module

public import SymPlGH.Even.Direct.White.WhiteBigonChord

/-!
# The interior of the white bigon after the splice

See Theorem 14.10. After the splice the interior `O : W → U` writes its output word on
the outer ribbon `e₁` of the strip of `A_L`, which the move removes: its nodes are the old nodes with the ribbon `u`
renamed `e₁` (`chordInterior`). Read at `e₁`, the renamed interior is the old interior read at `u`
(`regionValue_chordInterior`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The interior after the splice (Theorem 14.10): its nodes with the ribbon `u` renamed `e₁`. -/
def chordInterior (n : ChordNames) (Oold : List MacroVertex) : List MacroVertex :=
  Oold.map (renameNode fun e => if e = n.u then n.e₁ else e)

section Rename

variable {K : Type} [CommRing K] (A : Alphabet K)

/-- A node with renamed ports, read through the renaming, is the node: only the ribbons at its ports matter. -/
theorem vertexTensor_rename_ports (ws : WordProgram) (word word' : ℕ → Word) (c c' : ℕ → List ℕ) (σ : ℕ → ℕ)
    (v : MacroVertex) (words : ∀ p ∈ v.2, word' (σ p.1) = word p.1) (colours : ∀ p ∈ v.2, c' (σ p.1) = c p.1) :
    vertexTensor A ws word' c' (renameNode σ v) = vertexTensor A ws word c v := by
  have pw : (renameNode σ v).2.flatMap (portWord word') = v.2.flatMap (portWord word) := by
    simp only [renameNode,List.flatMap_map]
    exact List.flatMap_congr fun p hp => by simp only [portWord,words p hp]
  have pc : (renameNode σ v).2.flatMap (portColour c') = v.2.flatMap (portColour c) := by
    simp only [renameNode,List.flatMap_map]
    exact List.flatMap_congr fun p hp => by simp only [portColour,colours p hp]
  unfold vertexTensor
  rw [pw,pc]
  rfl

/-- A sum over ribbons apart from `u` and `e` commutes with reading `u` at the colour of `e`. -/
theorem sumCol_update_read (dim : ℕ → ℕ) (word : ℕ → Word) (u e : ℕ) (F G : (ℕ → List ℕ) → K)
    (FG : ∀ c, F c = G (Function.update c u (c e))) :
    ∀ (es : List ℕ), u ∉ es → e ∉ es → ∀ c : ℕ → List ℕ,
      sumCol dim word es F c = sumCol dim word es G (Function.update c u (c e))
  | [], _, _, c => FG c
  | x :: es, hu, he, c => by
      have xu : x ≠ u := fun h => hu (by rw [← h]; exact List.mem_cons_self)
      have xe : x ≠ e := fun h => he (by rw [← h]; exact List.mem_cons_self)
      simp only [sumCol]
      refine sumOver_congr dim _ fun l _ => ?_
      rw [sumCol_update_read dim word u e F G FG es (fun h => hu (List.mem_cons_of_mem _ h))
        (fun h => he (List.mem_cons_of_mem _ h)) (Function.update c x l)]
      congr 1
      rw [Function.update_of_ne (Ne.symm xe),Function.update_comm xu]

end Rename

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The interior after the splice reads at `e₁` what the interior read at `u`** (Theorem 14.10). -/
theorem regionValue_chordInterior (ws : WordProgram) (word word' : ℕ → Word) (n : ChordNames) (IO : List ℕ)
    (Oold : List MacroVertex) (uIO : n.u ∉ IO) (e₁IO : n.e₁ ∉ IO)
    (wIO : ∀ e ∈ IO, word' e = word e) (wPorts : ∀ e ∈ portList Oold, e ≠ n.u → word' e = word e)
    (wu : word' n.e₁ = word n.u) (c' : ℕ → List ℕ) :
    regionValue T.alphabet ws word' IO (chordInterior n Oold) c' =
      regionValue T.alphabet ws word IO Oold (Function.update c' n.u (c' n.e₁)) := by
  unfold regionValue
  rw [sumCol_congr_word T.alphabet.dim word word' IO wIO]
  refine sumCol_update_read T.alphabet.dim word n.u n.e₁ _ _ (fun c => ?_) IO uIO e₁IO c'
  simp only [chordInterior,List.map_map]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  simp only [Function.comp_apply]
  refine vertexTensor_rename_ports T.alphabet ws word word' (Function.update c n.u (c n.e₁)) c _ v
    (fun p hp => ?_) (fun p hp => ?_)
  · have pin : p.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
    by_cases h : p.1 = n.u
    · rw [ite_eq_left h,h,wu]
    · rw [ite_eq_right h,wPorts _ pin h]
  · by_cases h : p.1 = n.u
    · rw [ite_eq_left h,h,Function.update_self]
    · rw [ite_eq_right h,Function.update_of_ne h]

end ReplayTable

end SymPlGH.Record.Direct
