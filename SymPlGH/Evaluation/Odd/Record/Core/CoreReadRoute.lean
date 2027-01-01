module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWalkList
public import SymPlGH.Evaluation.Odd.Record.TokenWalk

/-!
# The visits reached in the walk of an island core, at their tokens and blocks

Lemma 14.36 (the readings of the nested fold of an island core; the supports from the leaves to
the root) and Section 14 (the postfix tokens).

The walk of a core visits the nodes of its enlarged root along the arms of the composites off the leaves of the walk
and of the tensor products (`WalkVisits`). Three facts place a reached visit:

* **its site**: where the arms move the right lift, the twist and the first token as the sites of the tokens do
  (`SiteArms`), the sites of the tokens of the subterm of a reached visit are the slice of the sites of the root at its
  tokens (`walkVisits_sites`), so the site at its root token is its lift and twist (`walkVisits_site_root`);
* **its place in the list of the visits** (`walkVisitList`): every reached visit is listed
  (`mem_walkVisitList_of_walkVisits`);
* **the block of the first arm of a composite**: where the arms move the index of the first definition as the blocks
  of `siteDefs` do (`BlockArms`), the blocks of the first arms of the composites reached off the leaves of the walk are
  distinct (`armPairs`, `nodup_armPairs`), so the root token of such a composite is read off the block of its first
  arm (`tokOfBlock`, `tokOfBlock_arm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open EvenProg (SubAt rootAt tokens_length_comp tokens_length_tensor tokens_length_pos)

/-! ## The sites of the reached visits -/

section Sites

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {V : Type} (node : V → CExpr S)
  (lift twist : V → H) (tok : V → ℕ) (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)

/-- **The arms move the lift, the twist and the first token as the sites of the tokens**: the first arm of a composite
keeps them, the second keeps the lift at the twist `1` after the tokens of the first; the first arm of a tensor product
is at the left lift of the output of the second with the twist of the second, the second keeps them after the tokens
of the first. -/
structure SiteArms : Prop where
  cl : ∀ v f g, node (armCL v f g) = f ∧ lift (armCL v f g) = lift v ∧ twist (armCL v f g) = twist v ∧
    tok (armCL v f g) = tok v
  cr : ∀ v f g, node (armCR v f g) = g ∧ lift (armCR v f g) = lift v ∧ twist (armCR v f g) = 1 ∧
    tok (armCR v f g) = tok v + f.tokens.length
  tl : ∀ v f g, node (armTL v f g) = f ∧ lift (armTL v f g) = permLift (outP g) (lift v) ∧
    twist (armTL v f g) = permTwist (inProgram g) (outP g) (lift v) * twist v ∧ tok (armTL v f g) = tok v
  tr : ∀ v f g, node (armTR v f g) = g ∧ lift (armTR v f g) = lift v ∧ twist (armTR v f g) = twist v ∧
    tok (armTR v f g) = tok v + f.tokens.length

omit [Group H] in
/-- The slice of a list of three parts at the first part. -/
theorem take_slice_left {α : Type} (L A B : List α) (x : α) (k : ℕ)
    (h : (L.drop k).take (A.length + B.length + 1) = A ++ B ++ [x]) : (L.drop k).take A.length = A := by
  have e : (L.drop k).take A.length = ((L.drop k).take (A.length + B.length + 1)).take A.length := by
    rw [List.take_take]
    congr 1
    omega
  rw [e, h, List.append_assoc, List.take_left' rfl]

omit [Group H] in
/-- The slice of a list of three parts at the second part. -/
theorem take_slice_mid {α : Type} (L A B : List α) (x : α) (k : ℕ)
    (h : (L.drop k).take (A.length + B.length + 1) = A ++ B ++ [x]) :
    (L.drop (k + A.length)).take B.length = B := by
  have e : (L.drop (k + A.length)).take B.length =
      (((L.drop k).take (A.length + B.length + 1)).drop A.length).take B.length := by
    rw [List.drop_take, List.drop_drop, List.take_take]
    congr 1
    omega
  rw [e, h, List.append_assoc, List.drop_left' rfl, List.take_left' rfl]

/-- **The sites of the tokens of a reached visit are the slice of the sites of the root at its tokens**, its tokens
lying among those of the root. -/
theorem walkVisits_sites (ha : SiteArms inProgram outP node lift twist tok armCL armCR armTL armTR) {v₀ v : V}
    (hv : WalkVisits carries island node armCL armCR armTL armTR v₀ v) :
    tok v₀ ≤ tok v ∧ tok v + (node v).tokens.length ≤ tok v₀ + (node v₀).tokens.length ∧
      ((tokenSitesOf inProgram outP carries island (node v₀) (lift v₀) (twist v₀)).drop (tok v - tok v₀)).take
          (node v).tokens.length = tokenSitesOf inProgram outP carries island (node v) (lift v) (twist v) := by
  induction hv with
  | root =>
      refine ⟨le_rfl, le_rfl, ?_⟩
      rw [Nat.sub_self, List.drop_zero, List.take_of_length_le (by rw [length_tokenSitesOf])]
  | @compL v f g _ hn hf ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨n1, l1, t1, k1⟩ := ha.cl v f g
      rw [hn] at h2 h3
      rw [tokenSitesOf, ite_eq_right (by simp [hf])] at h3
      have hA := length_tokenSitesOf inProgram outP carries island f (lift v) (twist v)
      have hB := length_tokenSitesOf inProgram outP carries island g (lift v) 1
      have hc := tokens_length_comp f g
      rw [hc, ← hA, ← hB] at h3
      refine ⟨by rw [k1]; exact h1, by rw [n1, k1]; omega, ?_⟩
      rw [n1, l1, t1, k1, ← hA]
      exact take_slice_left _ _ _ _ _ h3
  | @compR v f g _ hn hf ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨n1, l1, t1, k1⟩ := ha.cr v f g
      rw [hn] at h2 h3
      rw [tokenSitesOf, ite_eq_right (by simp [hf])] at h3
      have hA := length_tokenSitesOf inProgram outP carries island f (lift v) (twist v)
      have hB := length_tokenSitesOf inProgram outP carries island g (lift v) 1
      have hc := tokens_length_comp f g
      rw [hc, ← hA, ← hB] at h3
      refine ⟨by rw [k1]; omega, by rw [n1, k1]; omega, ?_⟩
      rw [n1, l1, t1, k1, show tok v + f.tokens.length - tok v₀ = tok v - tok v₀ + f.tokens.length by omega, ← hA,
        ← hB]
      exact take_slice_mid _ _ _ _ _ h3
  | @tensorL v f g _ hn ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨n1, l1, t1, k1⟩ := ha.tl v f g
      rw [hn] at h2 h3
      rw [tokenSitesOf] at h3
      have hA := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) (lift v))
        (permTwist (inProgram g) (outP g) (lift v) * twist v)
      have hB := length_tokenSitesOf inProgram outP carries island g (lift v) (twist v)
      have hc := tokens_length_tensor f g
      rw [hc, ← hA, ← hB] at h3
      refine ⟨by rw [k1]; exact h1, by rw [n1, k1]; omega, ?_⟩
      rw [n1, l1, t1, k1, ← hA]
      exact take_slice_left _ _ _ _ _ h3
  | @tensorR v f g _ hn ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨n1, l1, t1, k1⟩ := ha.tr v f g
      rw [hn] at h2 h3
      rw [tokenSitesOf] at h3
      have hA := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) (lift v))
        (permTwist (inProgram g) (outP g) (lift v) * twist v)
      have hB := length_tokenSitesOf inProgram outP carries island g (lift v) (twist v)
      have hc := tokens_length_tensor f g
      rw [hc, ← hA, ← hB] at h3
      refine ⟨by rw [k1]; omega, by rw [n1, k1]; omega, ?_⟩
      rw [n1, l1, t1, k1, show tok v + f.tokens.length - tok v₀ = tok v - tok v₀ + f.tokens.length by omega, ← hA,
        ← hB]
      exact take_slice_mid _ _ _ _ _ h3

/-- **The site at the root token of a reached visit is its lift and its twist.** -/
theorem walkVisits_site_root (ha : SiteArms inProgram outP node lift twist tok armCL armCR armTL armTR) {v₀ v : V}
    (hv : WalkVisits carries island node armCL armCR armTL armTR v₀ v) :
    (tokenSitesOf inProgram outP carries island (node v₀) (lift v₀) (twist v₀)).getD (rootAt (tok v) (node v) - tok v₀)
      none = some (lift v, twist v) := by
  obtain ⟨h1, -, h3⟩ := walkVisits_sites inProgram outP carries island node lift twist tok armCL armCR armTL armTR ha hv
  obtain ⟨l, hl⟩ := tokenSitesOf_eq_append inProgram outP carries island (node v) (lift v) (twist v)
  have hlen := length_tokenSitesOf inProgram outP carries island (node v) (lift v) (twist v)
  have hpos := tokens_length_pos (node v)
  rw [hl, List.length_append, List.length_singleton] at hlen
  have hidx : rootAt (tok v) (node v) - tok v₀ = (tok v - tok v₀) + l.length := by
    simp only [rootAt]
    omega
  have e1 : (((tokenSitesOf inProgram outP carries island (node v₀) (lift v₀) (twist v₀)).drop (tok v - tok v₀)).take
      (node v).tokens.length)[l.length]? = some (some (lift v, twist v)) := by
    rw [h3, hl]
    simp
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at e1
  rw [hidx, List.getD_eq_getElem?_getD, e1]
  rfl

end Sites

/-! ## The reached visits are listed -/

section Listed

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {V : Type}
  (node : V → CExpr S) (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)

variable {node armCL armCR armTL armTR} in
/-- **The visits listed from a reached visit are listed from the root.** -/
theorem walkVisitList_subset_of_walkVisits (hCL : ∀ v f g, node (armCL v f g) = f)
    (hCR : ∀ v f g, node (armCR v f g) = g) (hTL : ∀ v f g, node (armTL v f g) = f)
    (hTR : ∀ v f g, node (armTR v f g) = g) {v₀ v : V}
    (hv : WalkVisits carries island node armCL armCR armTL armTR v₀ v) :
    ∀ w ∈ walkVisitList carries island armCL armCR armTL armTR (node v) v,
      w ∈ walkVisitList carries island armCL armCR armTL armTR (node v₀) v₀ := by
  induction hv with
  | root => exact fun w hw => hw
  | @compL v f g _ hn hf ih =>
      intro w hw
      rw [hCL] at hw
      refine ih w ?_
      rw [hn, walkVisitList, ite_eq_right (by simp [hf])]
      exact List.mem_append_left _ (List.mem_append_left _ hw)
  | @compR v f g _ hn hf ih =>
      intro w hw
      rw [hCR] at hw
      refine ih w ?_
      rw [hn, walkVisitList, ite_eq_right (by simp [hf])]
      exact List.mem_append_left _ (List.mem_append_right _ hw)
  | @tensorL v f g _ hn ih =>
      intro w hw
      rw [hTL] at hw
      refine ih w ?_
      rw [hn, walkVisitList]
      exact List.mem_append_left _ (List.mem_append_left _ hw)
  | @tensorR v f g _ hn ih =>
      intro w hw
      rw [hTR] at hw
      refine ih w ?_
      rw [hn, walkVisitList]
      exact List.mem_append_left _ (List.mem_append_right _ hw)

/-- A node is the last visit listed from it. -/
theorem mem_walkVisitList_self : ∀ (c : CExpr S) (v : V),
    (c, v) ∈ walkVisitList carries island armCL armCR armTL armTR c v
  | .comp f g, v => by
      rw [walkVisitList]
      split_ifs
      · exact List.mem_singleton_self _
      · exact List.mem_append_right _ (List.mem_singleton_self _)
  | .tensor f g, v => by
      rw [walkVisitList]
      exact List.mem_append_right _ (List.mem_singleton_self _)
  | .occ _, v => List.mem_singleton_self _
  | .read _, v => List.mem_singleton_self _
  | .table _ _ _, v => List.mem_singleton_self _
  | .identity _, v => List.mem_singleton_self _
  | .cup _, v => List.mem_singleton_self _
  | .cap _, v => List.mem_singleton_self _
  | .select _, v => List.mem_singleton_self _

variable {node armCL armCR armTL armTR} in
/-- **Every reached visit is listed** with its subterm. -/
theorem mem_walkVisitList_of_walkVisits (hCL : ∀ v f g, node (armCL v f g) = f)
    (hCR : ∀ v f g, node (armCR v f g) = g) (hTL : ∀ v f g, node (armTL v f g) = f)
    (hTR : ∀ v f g, node (armTR v f g) = g) {v₀ v : V}
    (hv : WalkVisits carries island node armCL armCR armTL armTR v₀ v) :
    (node v, v) ∈ walkVisitList carries island armCL armCR armTL armTR (node v₀) v₀ :=
  walkVisitList_subset_of_walkVisits carries island hCL hCR hTL hTR hv _
    (mem_walkVisitList_self carries island armCL armCR armTL armTR _ _)

end Listed

/-! ## The blocks of the first arms of the composites -/

section Blocks

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {V : Type}
  (node : V → CExpr S) (tok st : V → ℕ) (armCL armCR armTL armTR : V → CExpr S → CExpr S → V) (W : ℕ)

/-- **The arms move the index of the first definition as the blocks of `siteDefs` do**: the first arm keeps it, the
second follows the blocks of the visits of the first. -/
structure BlockArms : Prop where
  cl : ∀ v f g, st (armCL v f g) = st v
  cr : ∀ v f g, st (armCR v f g) = st v + W * evalVisits carries island f
  tl : ∀ v f g, st (armTL v f g) = st v
  tr : ∀ v f g, st (armTR v f g) = st v + W * evalVisits carries island f

/-- **The blocks of the first arms of the composites off the leaves of the walk, with their root tokens**, in the order
of the visits: the block of the first arm of `.comp f g` is the last block of the visits of `f`. -/
def armPairs : CExpr S → V → List (ℕ × ℕ)
  | .comp f g, v =>
      if (island (.comp f g) || occReadNode carries f g) = true then []
      else armPairs f (armCL v f g) ++ armPairs g (armCR v f g) ++
        [(st v + W * evalVisits carries island f - W, rootAt (tok v) (.comp f g))]
  | .tensor f g, v => armPairs f (armTL v f g) ++ armPairs g (armTR v f g)
  | _, _ => []

/-- **The blocks of the first arms lie in the blocks of the visits of the node, below its own block.** -/
theorem armPairs_range (hb : BlockArms carries island st armCL armCR armTL armTR W) (hW : 1 ≤ W) :
    ∀ (c : CExpr S) (v : V), ∀ k ∈ (armPairs carries island tok st armCL armCR armTL armTR W c v).map Prod.fst,
      st v ≤ k ∧ k + W < st v + W * evalVisits carries island c
  | .comp f g, v, k, hk => by
      have hef := one_le_evalVisits carries island f
      have heg := one_le_evalVisits carries island g
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · simp [armPairs, hi] at hk
      · have hi' : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        have hev : evalVisits carries island (.comp f g) =
            evalVisits carries island f + evalVisits carries island g + 1 := by
          rw [evalVisits, ite_eq_right (by simp [hi'])]
        rw [armPairs, ite_eq_right hi] at hk
        simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hk
        rw [hev, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have hWf : W ≤ W * evalVisits carries island f := Nat.le_mul_of_pos_right W hef
        have hWg : W ≤ W * evalVisits carries island g := Nat.le_mul_of_pos_right W heg
        rcases hk with (hk | hk) | rfl
        · obtain ⟨h1, h2⟩ := armPairs_range hb hW f _ k hk
          rw [hb.cl] at h1 h2
          exact ⟨h1, by omega⟩
        · obtain ⟨h1, h2⟩ := armPairs_range hb hW g _ k hk
          rw [hb.cr] at h1 h2
          exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
  | .tensor f g, v, k, hk => by
      have hef := one_le_evalVisits carries island f
      have heg := one_le_evalVisits carries island g
      have hev : evalVisits carries island (.tensor f g) =
          evalVisits carries island f + evalVisits carries island g + 1 := rfl
      rw [armPairs] at hk
      simp only [List.map_append, List.mem_append] at hk
      rw [hev, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rcases hk with hk | hk
      · obtain ⟨h1, h2⟩ := armPairs_range hb hW f _ k hk
        rw [hb.tl] at h1 h2
        exact ⟨h1, by omega⟩
      · obtain ⟨h1, h2⟩ := armPairs_range hb hW g _ k hk
        rw [hb.tr] at h1 h2
        exact ⟨by omega, by omega⟩
  | .occ _, _, k, hk => by simp [armPairs] at hk
  | .read _, _, k, hk => by simp [armPairs] at hk
  | .table _ _ _, _, k, hk => by simp [armPairs] at hk
  | .identity _, _, k, hk => by simp [armPairs] at hk
  | .cup _, _, k, hk => by simp [armPairs] at hk
  | .cap _, _, k, hk => by simp [armPairs] at hk
  | .select _, _, k, hk => by simp [armPairs] at hk

/-- **The blocks of the first arms are distinct.** -/
theorem nodup_armPairs (hb : BlockArms carries island st armCL armCR armTL armTR W) (hW : 1 ≤ W) :
    ∀ (c : CExpr S) (v : V), ((armPairs carries island tok st armCL armCR armTL armTR W c v).map Prod.fst).Nodup
  | .comp f g, v => by
      have hef := one_le_evalVisits carries island f
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · simp [armPairs, hi]
      · rw [armPairs, ite_eq_right hi]
        simp only [List.map_append, List.map_cons, List.map_nil]
        have hF := armPairs_range carries island tok st armCL armCR armTL armTR W hb hW f (armCL v f g)
        have hG := armPairs_range carries island tok st armCL armCR armTL armTR W hb hW g (armCR v f g)
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨nodup_armPairs hb hW f _, nodup_armPairs hb hW g _, ?_⟩, List.nodup_singleton _, ?_⟩
        · intro a ha b hb' hab
          obtain ⟨-, h2⟩ := hF a ha
          obtain ⟨h1, -⟩ := hG b hb'
          rw [hb.cl] at h2
          rw [hb.cr] at h1
          omega
        · intro a ha b hb'
          rw [List.mem_singleton] at hb'
          subst hb'
          intro hab
          rw [List.mem_append] at ha
          rcases ha with ha | ha
          · obtain ⟨-, h2⟩ := hF a ha
            rw [hb.cl] at h2
            omega
          · obtain ⟨h1, -⟩ := hG a ha
            rw [hb.cr] at h1
            have : W ≤ W * evalVisits carries island f := Nat.le_mul_of_pos_right W hef
            omega
  | .tensor f g, v => by
      rw [armPairs]
      simp only [List.map_append]
      have hF := armPairs_range carries island tok st armCL armCR armTL armTR W hb hW f (armTL v f g)
      have hG := armPairs_range carries island tok st armCL armCR armTL armTR W hb hW g (armTR v f g)
      rw [List.nodup_append]
      refine ⟨nodup_armPairs hb hW f _, nodup_armPairs hb hW g _, ?_⟩
      intro a ha b hb' hab
      obtain ⟨-, h2⟩ := hF a ha
      obtain ⟨h1, -⟩ := hG b hb'
      rw [hb.tl] at h2
      rw [hb.tr] at h1
      omega
  | .occ _, _ => by simp [armPairs]
  | .read _, _ => by simp [armPairs]
  | .table _ _ _, _ => by simp [armPairs]
  | .identity _, _ => by simp [armPairs]
  | .cup _, _ => by simp [armPairs]
  | .cap _, _ => by simp [armPairs]
  | .select _, _ => by simp [armPairs]

/-- **The block of the first arm of a reached composite off the leaves of the walk is listed with its root token.** -/
theorem mem_armPairs_of_walkVisits (hCL : ∀ v f g, node (armCL v f g) = f)
    (hCR : ∀ v f g, node (armCR v f g) = g) (hTL : ∀ v f g, node (armTL v f g) = f)
    (hTR : ∀ v f g, node (armTR v f g) = g) {v₀ v : V}
    (hv : WalkVisits carries island node armCL armCR armTL armTR v₀ v)
    {f g : CExpr S} (hn : node v = .comp f g) (hf : (island (.comp f g) || occReadNode carries f g) = false) :
    (st v + W * evalVisits carries island f - W, rootAt (tok v) (.comp f g)) ∈
      armPairs carries island tok st armCL armCR armTL armTR W (node v₀) v₀ := by
  suffices h : ∀ {v : V}, WalkVisits carries island node armCL armCR armTL armTR v₀ v →
      ∀ x ∈ armPairs carries island tok st armCL armCR armTL armTR W (node v) v,
        x ∈ armPairs carries island tok st armCL armCR armTL armTR W (node v₀) v₀ by
    refine h hv _ ?_
    rw [hn, armPairs, ite_eq_right (by simp [hf])]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  intro v hv
  induction hv with
  | root => exact fun x hx => hx
  | @compL v f g _ hn hf ih =>
      intro x hx
      rw [hCL] at hx
      refine ih x ?_
      rw [hn, armPairs, ite_eq_right (by simp [hf])]
      exact List.mem_append_left _ (List.mem_append_left _ hx)
  | @compR v f g _ hn hf ih =>
      intro x hx
      rw [hCR] at hx
      refine ih x ?_
      rw [hn, armPairs, ite_eq_right (by simp [hf])]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
  | @tensorL v f g _ hn ih =>
      intro x hx
      rw [hTL] at hx
      refine ih x ?_
      rw [hn, armPairs]
      exact List.mem_append_left _ hx
  | @tensorR v f g _ hn ih =>
      intro x hx
      rw [hTR] at hx
      refine ih x ?_
      rw [hn, armPairs]
      exact List.mem_append_right _ hx

/-- **The root token of the composite whose first arm has a block**, among the composites reached off the leaves of
the walk from `v₀`; `0` at the other blocks. -/
def tokOfBlock (v₀ : V) (b : ℕ) : ℕ :=
  (((armPairs carries island tok st armCL armCR armTL armTR W (node v₀) v₀).find? fun x => x.1 == b).map
    Prod.snd).getD 0

/-- In a list of pairs with distinct first entries, the first pair with a first entry is the listed one. -/
theorem find?_fst_eq_of_nodup {l : List (ℕ × ℕ)} (hl : (l.map Prod.fst).Nodup) {x : ℕ × ℕ} (hx : x ∈ l) :
    l.find? (fun y => y.1 == x.1) = some x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
      rw [List.map_cons, List.nodup_cons] at hl
      rw [List.find?_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · have hne : y.1 ≠ x.1 := fun h => hl.1 (h ▸ List.mem_map_of_mem hx)
        have hb : (y.1 == x.1) = false := by simp [hne]
        rw [hb]
        exact ih hl.2 hx

/-- **The root token of a reached composite off the leaves of the walk is read off the block of its first arm.** -/
theorem tokOfBlock_arm (hb : BlockArms carries island st armCL armCR armTL armTR W) (hW : 1 ≤ W)
    (hCL : ∀ v f g, node (armCL v f g) = f) (hCR : ∀ v f g, node (armCR v f g) = g)
    (hTL : ∀ v f g, node (armTL v f g) = f) (hTR : ∀ v f g, node (armTR v f g) = g) {v₀ v : V}
    (hv : WalkVisits carries island node armCL armCR armTL armTR v₀ v) {f g : CExpr S} (hn : node v = .comp f g)
    (hf : (island (.comp f g) || occReadNode carries f g) = false) :
    tokOfBlock carries island node tok st armCL armCR armTL armTR W v₀
      (st v + W * evalVisits carries island f - W) = rootAt (tok v) (.comp f g) := by
  have hmem := mem_armPairs_of_walkVisits carries island node tok st armCL armCR armTL armTR W hCL hCR hTL hTR hv hn hf
  have hfind := find?_fst_eq_of_nodup (nodup_armPairs carries island tok st armCL armCR armTL armTR W hb hW _ v₀)
    hmem
  unfold tokOfBlock
  rw [hfind]
  rfl

end Blocks

end SymPlGH.Evaluation.Odd.Record
