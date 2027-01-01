module

public import SymPlGH.Source.Permutation.PermutationSelectedReturn
public import SymPlGH.Source.Permutation.PermutationMarkedWordFilter

/-!
# A filtered cyclic row reads the selected rotation

On a row closed under the ambient permutation, first return
along its filtered word picks the same successor as the induced
rotation on the whole selected carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

variable {A : Type} [Fintype A] [DecidableEq A]
variable (turn : Equiv.Perm A) (keep : A → Prop) [DecidablePred keep]
variable (word : List A) (distinct : word.Nodup)

include distinct in
/-- A certified cyclic row can be compressed locally even when
other ambient cycles also have retained points. -/
theorem selectedReturn_fromWord
    (step : ∀ d ∈ word, turn d = word.formPerm d)
    (point : {d // keep d}) (member : point.val ∈ word) :
    (selectedReturn turn keep point).val =
      (word.filter (fun d => decide (keep d))).formPerm point.val := by
  let selected := word.filter fun d => decide (keep d)
  have inside (n : ℕ) : (turn ^ n) point.val ∈ word := by
    induction n with
    | zero => simpa only [pow_zero,Equiv.Perm.one_apply] using member
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,step _ ih]
      exact List.formPerm_apply_mem_of_mem ih
  have original : FirstReturnOnMarked turn {d | d ∈ word} word.formPerm := by
    intro d hd
    refine ⟨1,Nat.one_pos,?_,?_⟩
    · simpa only [pow_one] using step d hd
    · intro k positive shorter
      omega
  have filtered := original.filter_formPerm turn (fun d => decide (keep d)) word distinct
  have listed : point.val ∈ selected := List.mem_filter.mpr ⟨member,decide_eq_true_eq.mpr point.property⟩
  have next : selected.formPerm point.val ∈ selected :=
    List.formPerm_apply_mem_of_mem listed
  obtain ⟨s,spos,found,skip⟩ := filtered point.val listed
  obtain ⟨n,npos,arrived,avoid⟩ := selectedReturn_firstReturn turn keep point
  have noEarlier : ¬ n < s := by
    intro before
    apply skip n npos before
    refine List.mem_filter.mpr ⟨inside n,?_⟩
    rw [arrived]
    exact decide_eq_true_eq.mpr (selectedReturn turn keep point).property
  have noLater : ¬ s < n := by
    intro before
    let target : {d // keep d} := ⟨_,decide_eq_true_eq.mp (List.mem_filter.mp next).2⟩
    exact avoid s spos before target found
  have equal : n = s := by omega
  exact arrived.symm.trans (equal ▸ found)

variable (reverseStep : ∀ d ∈ word, turn.symm d = word.formPerm d)

include distinct reverseStep in
/-- The inverse of the selected rotation is the successor in the
printed cyclic row, including wraparound. -/
theorem selectedReturn_symm_fromWord
    (point : {d // keep d}) (member : point.val ∈ word) :
    ((selectedReturn turn keep).symm point).val =
      (word.filter (fun d => decide (keep d))).formPerm point.val := by
  let selected := word.filter fun d => decide (keep d)
  have retained : selected.formPerm point.val ∈ selected :=
    List.formPerm_apply_mem_of_mem (List.mem_filter.mpr ⟨member,decide_eq_true_eq.mpr point.property⟩)
  let next : {d // keep d} := ⟨selected.formPerm point.val,decide_eq_true_eq.mp (List.mem_filter.mp retained).2⟩
  have backward (d : A) (listed : d ∈ word.reverse) : turn d = word.reverse.formPerm d := by
    rw [List.formPerm_reverse]
    change turn d = word.formPerm.symm d
    have known : word.formPerm.symm d ∈ word := by
      apply List.mem_of_formPerm_apply_mem (l := word)
      simpa only [Equiv.apply_symm_apply] using List.mem_reverse.mp listed
    apply turn.symm.injective
    rw [Equiv.symm_apply_apply,reverseStep _ known,Equiv.apply_symm_apply]
  have nextListed : next.val ∈ word.reverse := by
    apply List.mem_reverse.mpr
    exact (List.mem_filter.mp retained).1
  have read := selectedReturn_fromWord turn keep word.reverse
    (List.nodup_reverse.mpr distinct) backward next nextListed
  rw [List.filter_reverse,List.formPerm_reverse] at read
  have round : (selectedReturn turn keep) next = point := by
    apply Subtype.ext
    exact read.trans (selected.formPerm.symm_apply_apply point.val)
  have eq := (Equiv.symm_apply_eq (selectedReturn turn keep)).mpr round.symm
  exact congrArg Subtype.val eq

end SymPlGH.Source.Permutation
