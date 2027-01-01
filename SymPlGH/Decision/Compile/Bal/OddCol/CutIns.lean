module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradOK
public import SymPlGH.Decision.Compile.Bal.Graded.CutIdx

/-!
# The input letters of a graded table at the cut letters of its bridges

Section 44, completeness direction.

* `GradTab.CutIns`: the input letters of a graded table are the cut letters of its bridges, each read on its object
  `L`, and the bridges are distinct letters;
* at a completion: the entry of the input letter of a cut letter is the first answer entry with its letter list
  (`cutEnt_cutIns`), every cut letter of the codes of the carriers and every empty path has an input letter
  (`cutsCovered_gpart`), and the entries along a word with listed inner indices are those of the input letters of its
  cut letters (`pathEnts_cutIns`);
* the word of the input letters of the cut letters is read on the product word of the cut letters (`mreal_cutLsI`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

section Ins

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

/-- **The input letters of a graded table are the cut letters of its bridges** (Section 44: the new input letters
`Z` at `o` are `L(X) = D'_i X D_j` for a cut letter `X` or a unit path): each input letter is read on the object `L` of
one cut letter, and the two ends of the bridges are distinct letters. -/
structure GradTab.CutIns (T : GradTab G R D z O Gs) where
  ιc : Cut.CL T.br ≃ T.inp.ι
  hZ : ∀ t, T.inp.Z (ιc t) = Cut.Lc T.br t
  cD_inj : Function.Injective T.cD
  cD'_inj : Function.Injective T.cD'

/-- The carrier codes of the input letters are distinct. -/
theorem carrierCode_injective : Function.Injective (carrierCode G R D z) := by
  rintro (b | e) (b' | e') h
  · simp only [carrierCode, Nat.add_left_cancel_iff] at h
    cases b <;> cases b' <;> simp_all
  · exact e'.elim
  · exact e.elim
  · exact e.elim

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms

/-- The code of `D_i` at the bridge entry of `i`. -/
theorem dC_gpart (i : T.br.I) : dC (GP).brg (T.eI.symm i).val = T.cD i + 1 := by
  unfold dC
  rw [T.brg_getD hz F.k N₀ ms (T.eI.symm i).isLt]
  simp only [brgEntry, (T.eI.symm i).isLt, ↓reduceDIte, T.eI_val]

/-- The code of `D'_i` at the bridge entry of `i`. -/
theorem dPC_gpart (i : T.br.I) : dPC (GP).brg (T.eI.symm i).val = T.cD' i + 1 := by
  unfold dPC
  rw [T.brg_getD hz F.k N₀ ms (T.eI.symm i).isLt]
  simp only [brgEntry, (T.eI.symm i).isLt, ↓reduceDIte, T.eI_val]

/-- The letter list of the answer entry of an input letter is the letter list of its object. -/
theorem ans_getElem {zi : ℕ} (h : zi < (GP).ans.length) :
    ((GP).ans[zi]).1 = (extData G R D hz O).flatCat.ol (T.inp.Z (T.eZ ⟨zi, by
      rw [T.ans_gpartOf hz F.k N₀ ms, List.length_map, List.length_range] at h; exact h⟩)) := by
  have h' : zi < T.nZ := by rw [T.ans_gpartOf hz F.k N₀ ms, List.length_map, List.length_range] at h; exact h
  have e : (GP).ans[zi] = T.ansEntry hz F.k N₀ zi := by
    simp only [T.ans_gpartOf hz F.k N₀ ms, List.getElem_map, List.getElem_range]
  rw [e]
  simp only [ansEntry, h', ↓reduceDIte]

/-- **The letter list of the object `L` of a cut letter** at the bridge entries of the grading part. -/
theorem ol_Lc_gpart (t : Cut.CL T.br) : (extData G R D hz O).flatCat.ol (Cut.Lc T.br t) =
    GradRd.cutCodesB (GP).brg (carrierCode G R D z) (fun i => (T.eI.symm i).val) t := by
  rcases t with ⟨x, i, k⟩ | ⟨i, k⟩
  · rcases x with b | e
    · show (extData G R D hz O).flatCat.ol (T.br.Db' i ⊗ ((woD G R D z O b ⊗ 𝟙_ _) ⊗ T.br.Db k)) = _
      rw [FlatCat.ol_tensor, FlatCat.ol_tensor, FlatCat.ol_tensor, T.ol_Db' hz i, T.ol_Db hz k]
      simp only [GradRd.cutCodesB, loC, rlC, T.dC_gpart hz ms, T.dPC_gpart hz ms, carrierCode]
      congr 2
      show [(bimDims G R D z).length + b.toNat + 1] ++ [0] = _
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      omega
    · exact e.elim
  · show (extData G R D hz O).flatCat.ol (T.br.Db' i ⊗ (𝟙_ _ ⊗ T.br.Db k)) = _
    rw [FlatCat.ol_tensor, FlatCat.ol_tensor, T.ol_Db' hz i, T.ol_Db hz k]
    simp only [GradRd.cutCodesB, loC, rlC, T.dC_gpart hz ms, T.dPC_gpart hz ms]
    rfl

/-- **The entry of the input letter of a cut letter** is the first answer entry with the letter list of its object
`L`. -/
theorem cutEnt_cutIns (hci : T.CutIns) (t : Cut.CL T.br) :
    cutEnt (GP).ans (GradRd.cutCodesB (GP).brg (carrierCode G R D z) (fun i => (T.eI.symm i).val) t) =
      (T.eZ.symm (hci.ιc t)).val := by
  have hlen : (GP).ans.length = T.nZ := by rw [T.ans_gpartOf hz F.k N₀ ms, List.length_map, List.length_range]
  have hcode : ∀ t' : Cut.CL T.br, (extData G R D hz O).flatCat.ol (T.inp.Z (hci.ιc t')) =
      GradRd.cutCodesB (GP).brg (carrierCode G R D z) (fun i => (T.eI.symm i).val) t' := fun t' => by
    rw [hci.hZ t']
    exact T.ol_Lc_gpart hz ms t'
  have hinj := GradRd.cutCodesB_injective (GP).brg (idx := fun i => (T.eI.symm i).val)
    (carrierCode_injective (G := G) (R := R) (D := D) (z := z))
    (fun i j h => hci.cD_inj (by simpa [T.dC_gpart hz ms] using h))
    (fun i j h => hci.cD'_inj (by simpa [T.dPC_gpart hz ms] using h))
  have hzi : (T.eZ.symm (hci.ιc t)).val < (GP).ans.length := by rw [hlen]; exact (T.eZ.symm (hci.ιc t)).isLt
  unfold cutEnt
  rw [List.findIdx_eq hzi]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [T.ans_getElem hz ms hzi, decide_eq_true_eq]
    have e : T.eZ ⟨(T.eZ.symm (hci.ιc t)).val, (T.eZ.symm (hci.ιc t)).isLt⟩ = hci.ιc t := by simp
    rw [e, hcode t]
  · rw [T.ans_getElem hz ms (lt_trans hj hzi), decide_eq_false_iff_not]
    intro h
    have hj' : j < T.nZ := by have := (T.eZ.symm (hci.ιc t)).isLt; omega
    have e : T.eZ ⟨j, hj'⟩ = hci.ιc (hci.ιc.symm (T.eZ ⟨j, hj'⟩)) := by simp
    rw [e, hcode] at h
    have h2 := hinj h
    have h3 : T.eZ ⟨j, hj'⟩ = hci.ιc t := by rw [← h2]; simp
    have h4 : (⟨j, hj'⟩ : Fin T.nZ) = T.eZ.symm (hci.ιc t) := by rw [← h3]; simp
    have h5 := congrArg Fin.val h4
    simp only at h5
    omega

/-- **Every cut letter of the codes of the carriers and every empty path has an input letter** at the completion. -/
theorem cutsCovered_gpart (hci : T.CutIns) {cs : List ℕ} (hcs : ∀ c ∈ cs, ∃ x, carrierCode G R D z x = c) :
    cutsCovered (GP).ans (GP).brg cs = true := by
  have hlen : (GP).ans.length = T.nZ := by rw [T.ans_gpartOf hz F.k N₀ ms, List.length_map, List.length_range]
  have hb : (GP).brg.length = T.nI := T.length_brg_gpartOf hz F.k N₀ ms
  have key : ∀ t : Cut.CL T.br, cutEnt (GP).ans
      (GradRd.cutCodesB (GP).brg (carrierCode G R D z) (fun i => (T.eI.symm i).val) t) < (GP).ans.length := by
    intro t
    rw [T.cutEnt_cutIns hz ms hci t, hlen]
    exact (T.eZ.symm (hci.ιc t)).isLt
  unfold cutsCovered
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun c hc i hi k hk' => ?_, fun i hi k hk' => ?_⟩
  · obtain ⟨x, rfl⟩ := hcs c hc
    rw [hb] at hi hk'
    have h := key (.inl (x, T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩))
    simpa [GradRd.cutCodesB] using h
  · rw [hb] at hi hk'
    have h := key (.inr (T.eI ⟨i, hi⟩, T.eI ⟨k, hk'⟩))
    simpa [GradRd.cutCodesB] using h

/-- **The entries along a word with listed inner indices are those of the input letters of its cut letters** at the
completion. -/
theorem pathEnts_cutIns (hci : T.CutIns) (w : List (Bool ⊕ Empty)) (i k : T.br.I) (p : List T.br.I)
    (hp : p.length = w.length - 1) :
    pathEnts (GP).ans (GP).brg (w.map (carrierCode G R D z)) (T.eI.symm i).val (T.eI.symm k).val
        (p.map fun j => (T.eI.symm j).val) =
      ((GradRd.cutLsI T.br w i k p).map hci.ιc).map fun e => (T.eZ.symm e).val := by
  rw [GradRd.pathEnts_cutLsI (GP).ans (GP).brg (carrierCode G R D z) (fun j => (T.eI.symm j).val) w i k p hp,
    List.map_map]
  refine List.map_congr_left fun t _ => ?_
  exact T.cutEnt_cutIns hz ms hci t

/-- **The word of the input letters of the cut letters is read on their product word.** -/
theorem mreal_cutLsI (hci : T.CutIns) (w : List (Bool ⊕ Empty)) (i k : T.br.I) (p : List T.br.I) :
    mreal T.gc T.inp (inWord T.gc T.inp ((GradRd.cutLsI T.br w i k p).map hci.ιc)) =
      real (Cut.Lc T.br) (GradRd.PwI T.br w i k p) := by
  rw [← GradRd.liftV_PwI T.br T.gc T.inp hci.ιc w i k p]
  exact real_liftV T.gc T.inp (cutIn T.gc T.inp T.br hci.ιc) hci.hZ _

end GradTab

end Ins

end SymPlGH.Decision.Compile.Bal.OddCol
