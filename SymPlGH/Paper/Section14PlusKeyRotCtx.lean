module

public import SymPlGH.Paper.Section14PlusLiftRotMap

/-!
# Reading transport contexts at the keys of a rotated map

The port list is indexed from the outside in. The expression stores the
reader of its last port first. The suffix beside each reader contains the
port just crossed, including when the suffix has only one port.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws0 : WordProgram) (X : CompressedExpansion P.R.signature)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐘" ps:arg => (Cat.pws ws0 ps).map X.letterOf
local notation "𝐂" => CExpr.cctx X (Cat.plusProgram ws0)

private theorem ctx_transF_cons (M : ℕ) (q : ℕ × Bool) (qs : List (ℕ × Bool)) :
    𝐂 (Cat.transF ws0 (q :: qs) M) =
      𝐂 (Cat.transF ws0 qs M) ++ [𝐘 (q :: qs)] := by
  cases qs with
  | nil =>
    simp [PlusCatalogue.transF, PlusCatalogue.transB, CExpr.cctx, CExpr.ctgt, PlusCatalogue.pws]
  | cons p ps =>
    have hi : 𝐂 (Cat.idPorts ws0 (p :: ps)) = [] :=
      List.eq_nil_of_length_eq_zero ((length_cctx _ _ _).trans (pvc_idPorts _))
    rw [PlusCatalogue.transF]
    case x_2 => simp
    simp only [CExpr.cctx, List.map_nil, List.nil_append, PlusCatalogue.transB, List.map_cons,
      List.append_nil, hi, CExpr.ctgt, ctgt_idPorts, PlusCatalogue.pws, List.flatMap_cons, List.map_append]

private theorem ctx_transF_len (M : ℕ) (qs : List (ℕ × Bool)) (i : ℕ) (s : Bool) (off : ℕ) :
    (𝐂 (Cat.transF ws0 qs M)).length = (transFKeys i s off qs.length).length := by
  induction qs generalizing off with
  | nil => rfl
  | cons q qs ih =>
    rw [ctx_transF_cons, List.length_cons, transFKeys, List.length_append, List.length_append, ih (off + 1)]
    rfl

/-- The key and the context at the same index identify the same suffix. -/
theorem cctx_transF_key (i : ℕ) (s : Bool) (M : ℕ) (qs : List (ℕ × Bool)) (off m : ℕ) (key : PlusVarKey)
    (hk : (transFKeys i s off qs.length)[m]? = some key) :
    ∃ t < qs.length, key = .trans i s (off + t) ∧
      (𝐂 (Cat.transF ws0 qs M))[m]? = some (𝐘 (qs.drop t)) := by
  induction qs generalizing off with
  | nil => simp [transFKeys] at hk
  | cons q qs ih =>
    rw [List.length_cons, transFKeys] at hk
    rw [ctx_transF_cons]
    have e := ctx_transF_len Cat ws0 X M qs i s (off + 1)
    by_cases hm : m < (transFKeys i s (off + 1) qs.length).length
    · rw [List.getElem?_append_left hm] at hk
      obtain ⟨t, ht, he, hx⟩ := ih (off + 1) hk
      refine ⟨t + 1, by simp [ht], by rw [he, show off + 1 + t = off + (t + 1) by omega], ?_⟩
      rw [List.getElem?_append_left (by omega), List.drop_succ_cons]
      exact hx
    · have hm' := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.length_append, List.length_singleton] at hm'
      have he : m = (transFKeys i s (off + 1) qs.length).length := by omega
      rw [List.getElem?_append_right (by omega), he, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hk
      refine ⟨0, by simp, hk.symm, ?_⟩
      rw [List.getElem?_append_right (by omega), e, he, Nat.sub_self]
      rfl

/-- With offset zero the suffix starts at the index printed by the key. -/
theorem cctx_transF_trans (i : ℕ) (s : Bool) (M : ℕ) (qs : List (ℕ × Bool)) (m t : ℕ)
    (hk : (transFKeys i s 0 qs.length)[m]? = some (.trans i s t)) :
    t < qs.length ∧ (𝐂 (Cat.transF ws0 qs M)).getD m [] = 𝐘 (qs.drop t) := by
  obtain ⟨u, hu, he, hx⟩ := cctx_transF_key Cat ws0 X i s M qs 0 m _ hk
  simp only [Nat.zero_add, PlusVarKey.trans.injEq, true_and] at he
  subst t
  exact ⟨hu, by rw [List.getD_eq_getElem?_getD, hx, Option.getD_some]⟩

end SymPlGH.Paper.Section14Record
