module

public import SymPlGH.Paper.Section14PlusDiscC1Key
public import SymPlGH.Paper.Section14PlusDiscFamilySafePieces

/-!
# Rule 1 restricted to the earlier stations of each hole

This is the station-restricted form of the argument of Section14PlusDiscC1Key.
The value of a hole is still defined at every block by the denotation.
Only an earlier block has a code or a direction relation available in the fold.
The forward implication follows the actual chain at a nonzero parent.
The reverse implication uses the cutoff on the entire conjunction of labels.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

variable {r : ℕ} (dir : Fin r → M.PRow) (topC : Fin r → R.Perms)
  (ρ : H) (c : Fin M.blocks) (l₀ : List (ArrItem n)) (t₀ : List (List (Fin n)))
  {u : List (Fin n)} (Λ' : Expr S u (decodeArr S l₀ t₀).1)
  {Λs : Type} (μΛF : Λs → Expr.Labels R.Perms readers Λ') (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥)
  (condOf : Λs → (Fin (decodeArr S l₀ t₀).2.2.holes → Fin r) → Prop)

set_option hygiene false in
local notation "𝐤" => (decodeArr S l₀ t₀).2.2.holes

variable {Z : Type} (dom : Z → Prop) (val : Z → M.PRow) (μΛ : Z → Expr.Labels R.Perms readers Λ') (kk : Z → R.Perms)
  (lab : Z → (decodeArr S l₀ t₀).2.2.Local readers R.Perms)
  (fill : Z → (decodeArr S l₀ t₀).2.2.Filling readers R.Perms) (loc : Z → Λs)
  (innerV : Fin 𝐤 → Fin M.blocks → Z → M.PRow) (innerTop : Fin 𝐤 → Z → R.Perms) (code : Fin 𝐤 → Fin M.blocks → Z → Fin r)
  (ok : Fin 𝐤 → Fin M.blocks → Prop)

/-- Only the stations of the actual chain need to be available when the parent is nonzero.
Take `ok j b` to mean that the row lookup for that hole and station precedes the parent. -/
structure SafeC1Facts : Prop where
  hval : ∀ z, dom z → val z = rule1Lam ML T mat A readers hreaders act ρ c Λ' (μΛ z) (kk z) (decodeArr S l₀ t₀).2.2
    (lab z) (c1Vals ML T mat A readers hreaders ρ c (decodeArr S l₀ t₀).2.2 (lab z) (fill z))
  hinner : C1InnerValsHyp ML T mat A hreaders dom ρ l₀ t₀ lab fill innerV
  htops : C1InnerTopsHyp (M := M) T hreaders dom ρ l₀ t₀ lab innerTop
  htopc : ∀ z, dom z → ∀ j b, ok j b → innerV j b z ≠ 0 → topC (code j b z) = innerTop j z
  hcode : ∀ z, dom z → ∀ j b, ok j b → innerV j b z ≠ 0 → ∃ a : L.K, a ≠ 0 ∧ innerV j b z = a • dir (code j b z)
  hdec : C1DecodeHyp (M := M) T hreaders dom ρ l₀ t₀ Λ' μΛ lab loc μΛF itemsL tailL
  hvisit : ∀ z, dom z → val z ≠ 0 → ∀ j, ok j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j)
  hcond : ∀ z, dom z → (∀ j, ok j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j)) →
    (∀ j, innerV j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) z ≠ 0) →
    (c1Cond (laws := laws) T mat A act ρ l₀ t₀ Λ' μΛ kk lab z ↔
      condOf (loc z) fun j => code j (c1HoleSts T hreaders ρ c l₀ t₀ (lab z) j) z)

variable {ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc innerV
  innerTop code ok}

set_option hygiene false in
local notation "𝐬𝐭" z => c1HoleSts T hreaders ρ c l₀ t₀ (lab z)

theorem SafeC1Facts.zero
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) {z : Z} (hz : dom z) (hj : ∃ j, innerV j ((𝐬𝐭 z) j) z = 0) : val z = 0 := by
  obtain ⟨j, hj⟩ := hj
  rw [F.hval z hz]
  apply MultilinearMap.map_coord_zero _ j
  rw [c1Vals_decodeArr]
  show c1HoleRows ML T mat A hreaders ρ l₀ t₀ (lab z) (fill z) j ((𝐬𝐭 z) j) = 0
  rw [← F.hinner z hz]
  exact hj

set_option hygiene false in
local notation "𝛋" z => fun j => code j ((𝐬𝐭 z) j) z

/-- The items of the arrangement at a tuple and the items of its local label and directions differ only in the left
blocks of their holes, where the values of the keys of the discs of the body at their stations do not vanish. -/
theorem SafeC1Facts.omEq
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) {z : Z} (hz : dom z) (ho : ∀ j, ok j ((𝐬𝐭 z) j))
    (hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0) :
    OmEq T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))
      (c1ItemsK dir topC l₀ t₀ itemsL (loc z) (𝛋 z)) := by
  unfold c1ItemsK
  rw [← (F.hdec z hz).2.1, eraseHoles, setHolesF_setHolesF]
  have hcnt := holeCountR_c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)
  refine omEq_setHolesF T hreaders _ ρ c _ 0 _ (fun i hi => ?_) (fun i hi b hb => ?_)
  · have hi' : i < 𝐤 := hcnt ▸ hi
    simp only [c1HoleF, Nat.zero_add, hi', dite_true]
    rw [F.htopc z hz ⟨i, hi'⟩ _ (ho ⟨i, hi'⟩) (hJ ⟨i, hi'⟩), F.htops z hz ⟨i, hi'⟩]
  · have hi' : i < 𝐤 := hcnt ▸ hi
    simp only [c1HoleF, Nat.zero_add, hi', dite_true]
    have hst : (𝐬𝐭 z) ⟨i, hi'⟩ = b := by
      rw [c1HoleSts_getD]
      change ((holeStates T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c
        (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))).getD i none).getD c = b
      rw [hb]
      rfl
    have hne := hJ ⟨i, hi'⟩
    rw [hst] at hne
    obtain ⟨a, ha, he⟩ := F.hcode z hz ⟨i, hi'⟩ b (hst ▸ ho ⟨i, hi'⟩) hne
    rw [F.hinner z hz, c1HoleRows_getD] at he hne
    have := holeRowsL_block ML T mat A hreaders ρ l₀ t₀ (lab z) (fill z) i b a _ hne ha he
    rw [← this]
    simp only [hst]

/-- **The value of a key of Rule 1 is the map of its local label and directions** at the values of the keys of the
discs of its body at their stations, where these do not vanish. -/
theorem SafeC1Facts.val_eq
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) {z : Z} (hz : dom z) (ho : ∀ j, ok j ((𝐬𝐭 z) j))
    (hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0) :
    val z = c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf (loc z) (𝛋 z)
      (fun j => innerV j ((𝐬𝐭 z) j) z) := by
  have hcnt : holeCountR (itemsL (loc z)) = 𝐤 := by
    rw [← (F.hdec z hz).2.1, eraseHoles, holeCountR_setHolesF, holeCountR_c1RItems]
  rw [F.hval z hz]
  by_cases hc : c1Cond (laws := laws) T mat A act ρ l₀ t₀ Λ' μΛ kk lab z
  · have hco : condOf (loc z) (𝛋 z) := (F.hcond z hz ho hJ).mp hc
    have hLA := hc.2.1
    have hc' := hc
    unfold c1Cond at hc'
    unfold rule1Lam
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc')]
    unfold rule1Map c1Fm
    rw [dite_eq_left_of_eq_true (eq_true ⟨hco, hcnt⟩)]
    simp only [LinearMap.compMultilinearMap_apply]
    rw [(F.hdec z hz).1]
    congr 1
    have hsig : (⟨_, c1Map ML T mat A readers hreaders act ρ 1 1 c (decodeArr S l₀ t₀).2.2 (lab z)⟩ : C1Maps M) =
        c1MapRedS ML T mat A readers hreaders
          (rTree T hreaders act (tailL (loc z)) ρ 1 1 c (c1ItemsK dir topC l₀ t₀ itemsL (loc z) (𝛋 z))) := by
      rw [← c1MapRedS_c1Red, c1Red_eq_rTree T mat A hreaders act ρ 1 1 c l₀ t₀ (lab z) _ _
        (c1Rel_canon T hreaders ρ l₀ t₀ (lab z)) hLA,
        (omEq_rTree T hreaders act _ ρ c 1 1 _ _ (F.omEq hz ho hJ)).2.2, (F.hdec z hz).2.2]
    rw [sigma_domDomCongr _ _ hsig (by rw [c1MapRedS_rTree_fst, c1ItemsK, holeCountR_setHolesF, hcnt]),
      c1Vals_decodeArr]
    simp only [MultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    rw [F.hinner z hz]
  · have hco : ¬ condOf (loc z) (𝛋 z) := fun h => hc ((F.hcond z hz ho hJ).mpr h)
    have hc' := hc
    unfold c1Cond at hc'
    unfold rule1Lam
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc')]
    unfold c1Fm
    split_ifs with h
    · exact absurd h.1 hco
    · rfl

theorem SafeC1Facts.itemsK_eq
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) {z : Z} (hz : dom z) (κ : Fin 𝐤 → Fin r) :
    c1ItemsK dir topC l₀ t₀ itemsL (loc z) κ =
      setHolesF (c1HoleF dir topC l₀ t₀ κ) 0 (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)) := by
  unfold c1ItemsK
  rw [← (F.hdec z hz).2.1, eraseHoles, setHolesF_setHolesF]


/-- The support can be computed using only pieces whose holes have earlier rows. -/
theorem SafeC1Facts.given
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) (z : Z) :
    (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ (l : Λs) (κ : Fin 𝐤 → Fin r),
      (c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf l κ fun j => dir (κ j)) ≠ 0 ∧
        loc z = l ∧ ∀ j,
          let b := (c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL l κ j).getD c
          ok j b ∧ innerV j b z ≠ 0 ∧ code j b z = κ j := by
  have hcnt := holeCountR_c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)
  constructor
  · rintro ⟨hz, hne⟩
    have hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0 := fun j h0 => hne (F.zero hz ⟨j, h0⟩)
    have ho := F.hvisit z hz hne
    have hv := F.val_eq hz ho hJ
    choose a ha hav using fun j => F.hcode z hz j _ (ho j) (hJ j)
    refine ⟨hz, loc z, 𝛋 z, ?_, rfl, fun j => ?_⟩
    · intro h0
      apply hne
      rw [hv, multilinear_smul_args _ _ _ a hav, h0, smul_zero]
    · have hst : (𝐬𝐭 z) j =
          (c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL (loc z) (𝛋 z) j).getD c := by
        rw [c1HoleSts_getD, omEq_holeStates T hreaders _ ρ c _ _ (F.omEq hz ho hJ), (F.hdec z hz).2.2]
        rfl
      rw [← hst]
      exact ⟨ho j, hJ j, rfl⟩
  · rintro ⟨hz, l, κ, hgood, rfl, hv⟩
    refine ⟨hz, ?_⟩
    have hsome : ∀ j, ∃ b, c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL (loc z) κ j = some b := by
      exact fun j => Option.ne_none_iff_exists'.mp (c1StK_ne_none hgood j)
    choose bs hbs using hsome
    have hok : ∀ j, ok j (bs j) := fun j => by
      have h := hv j
      rw [hbs j] at h
      exact h.1
    have hvb : ∀ j, innerV j (bs j) z ≠ 0 ∧ code j (bs j) z = κ j := fun j => by
      have := hv j
      rw [hbs j] at this
      exact this.2
    have hsk : ∀ j : Fin 𝐤, (holeStates T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c
        (setHolesF (c1HoleF dir topC l₀ t₀ κ) 0 (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)))).getD j none =
          some (bs j) := fun j => by
      rw [← hbs j, c1StK, F.itemsK_eq hz, (F.hdec z hz).2.2]
    have hom' : OmEq' T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))
        (setHolesF (c1HoleF dir topC l₀ t₀ κ) 0 (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))) := by
      refine omEq'_setHolesF T hreaders _ ρ c _ 0 _ (fun i hi => ?_) (fun i hi b hb => ?_)
      · have hi' : i < 𝐤 := hcnt ▸ hi
        simp only [c1HoleF, Nat.zero_add, hi', dite_true]
        rw [← (hvb ⟨i, hi'⟩).2, F.htopc z hz ⟨i, hi'⟩ _ (hok ⟨i, hi'⟩) (hvb ⟨i, hi'⟩).1, F.htops z hz ⟨i, hi'⟩]
      · have hi' : i < 𝐤 := hcnt ▸ hi
        simp only [c1HoleF, Nat.zero_add, hi', dite_true]
        have hb' : b = bs ⟨i, hi'⟩ := by
          have := hsk ⟨i, hi'⟩
          rw [show ((⟨i, hi'⟩ : Fin 𝐤) : ℕ) = i from rfl, hb] at this
          exact Option.some.inj this
        subst hb'
        obtain ⟨hne, hk⟩ := hvb ⟨i, hi'⟩
        obtain ⟨a, ha, he⟩ := F.hcode z hz ⟨i, hi'⟩ _ (hok ⟨i, hi'⟩) hne
        rw [hk] at he
        rw [F.hinner z hz, c1HoleRows_getD] at he hne
        exact (holeRowsL_block ML T mat A hreaders ρ l₀ t₀ (lab z) (fill z) i _ a _ hne ha he).symm
    have homeq := omEq_of_omEq' T hreaders _ ρ c _ _ hom'
    have hst : ∀ j, (𝐬𝐭 z) j = bs j := fun j => by
      rw [c1HoleSts_getD, omEq_holeStates T hreaders _ ρ c _ _ homeq, hsk j]
      rfl
    have hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0 := fun j => by rw [hst j]; exact (hvb j).1
    have ho : ∀ j, ok j ((𝐬𝐭 z) j) := fun j => by rw [hst j]; exact hok j
    have hκ : (𝛋 z) = κ := funext fun j => by
      rw [hst j]; exact (hvb j).2
    choose a ha hav using fun j => F.hcode z hz j _ (ho j) (hJ j)
    rw [F.val_eq hz ho hJ, hκ, multilinear_smul_args _ (fun j => innerV j ((𝐬𝐭 z) j) z) (fun j => dir (κ j)) a
      (fun j => by rw [hav j]; exact congrArg (fun k => a j • dir k) (congrFun hκ j))]
    exact smul_ne_zero (prod_ne_zero_of ha) hgood


/-- The guarded table satisfies both reference and support clauses of `hgiven`.
Direction relations on missing rows are never queried. -/
theorem SafeC1Facts.pieces [Fintype Λs]
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) (Rl : ℕ → Z → Prop) (idxL : Λs → ℕ) (idxD : Fin 𝐤 → Fin M.blocks → Fin r → ℕ)
    (cut : ℕ) (hlabel : ∀ l, idxL l < cut) (hearlier : ∀ j b κ, idxD j b κ < cut ↔ ok j b)
    (hL : ∀ l z, Rl (idxL l) z ↔ dom z ∧ loc z = l)
    (hD : ∀ j b, ok j b → ∀ κ z, Rl (idxD j b κ) z ↔ dom z ∧ innerV j b z ≠ 0 ∧ code j b z = κ) :
    let pcs := safeC1Pieces cut
      (c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf idxL idxD)
    (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ i ∈ pc.2, i < cut) ∧
    ∀ z, (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ pc ∈ pcs, ∀ i ∈ pc.2, Rl i z := by
  refine ⟨safeC1Pieces_refs (fun pc hp => ?_), fun z => ?_⟩
  · obtain ⟨l, κ, _, rfl⟩ :=
      (mem_c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf idxL idxD _).mp hp
    rfl
  rw [F.given z]
  refine and_congr_right fun hz => ⟨?_, ?_⟩
  · rintro ⟨l, κ, hgood, hl, hv⟩
    refine ⟨_, mem_safeC1Pieces.mpr ⟨(mem_c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL
      tailL condOf idxL idxD _).mpr ⟨l, κ, hgood, rfl⟩, fun i hi => ?_⟩, fun i hi => ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact hlabel _
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
        exact (hearlier _ _ _).mpr (hv j).1
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact (hL l z).mpr ⟨hz, hl⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
        exact (hD j _ (hv j).1 _ z).mpr ⟨hz, (hv j).2⟩
  · rintro ⟨pc, hpc, hall⟩
    obtain ⟨hp, hb⟩ := mem_safeC1Pieces.mp hpc
    obtain ⟨l, κ, hgood, rfl⟩ :=
      (mem_c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf idxL idxD _).mp hp
    refine ⟨l, κ, hgood, ((hL l z).mp (hall _ List.mem_cons_self)).2, fun j => ?_⟩
    have ho := (hearlier j ((c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL l κ j).getD c) (κ j)).mp
      (hb _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    exact ⟨ho, ((hD _ _ ho _ z).mp (hall _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))).2⟩


variable [NeZero r]

/-- The chain of the codes at a tuple reads the codes of the keys of the discs of the body at their stations. -/
theorem SafeC1Facts.build
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) {z : Z} (cs : Fin 𝐤 → Fin M.blocks → Fin r)
    (hcs : ∀ j, cs j ((𝐬𝐭 z) j) = code j ((𝐬𝐭 z) j) z) :
    ∀ (xs : List 𝐈) (m : ℕ), m + holeCountR xs = 𝐤 →
      (∀ i, (holeStates T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c
        (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))).getD (m + i) none =
          (holeStates T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c xs).getD i none) →
      OmEq T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c xs (setHolesF (c1HoleF dir topC l₀ t₀ (𝛋 z)) m xs) →
      (c1BuildK T hreaders dir topC ρ c (c1RTailOf l₀ t₀ (lab z))
          (fun m b => if h : m < 𝐤 then cs ⟨m, h⟩ b else 0) m xs).1 =
          setHolesF (c1HoleF dir topC l₀ t₀ (𝛋 z)) m xs ∧
        ∀ i, i < holeCountR xs → (c1BuildK T hreaders dir topC ρ c (c1RTailOf l₀ t₀ (lab z))
          (fun m b => if h : m < 𝐤 then cs ⟨m, h⟩ b else 0) m xs).2.getD i 0 =
            (if h : m + i < 𝐤 then (𝛋 z) ⟨m + i, h⟩ else 0)
  | [], _, _, _, _ => ⟨rfl, fun i hi => absurd hi (by simp [holeCountR])⟩
  | .hole u pf g om :: l, m, hm, hinv, homeq => by
      have hm' : m + 1 + holeCountR l = 𝐤 := by simp only [holeCountR] at hm; omega
      have hmk : m < 𝐤 := by simp only [holeCountR] at hm; omega
      obtain ⟨-, -, -, -, hom'⟩ := homeq
      obtain ⟨ih1, ih2⟩ := F.build cs hcs l (m + 1) hm' (fun i => by
        have := hinv (i + 1)
        simpa [holeStates, show m + (i + 1) = m + 1 + i by omega] using this) hom'
      have hst : (rO T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c (c1BuildK T hreaders dir topC ρ c
          (c1RTailOf l₀ t₀ (lab z)) (fun m b => if h : m < 𝐤 then cs ⟨m, h⟩ b else 0) (m + 1) l).1).getD c =
          (𝐬𝐭 z) ⟨m, hmk⟩ := by
        rw [ih1, ← (omEq_rTree T hreaders act _ ρ c 1 1 _ _ hom').1, c1HoleSts_getD]
        have := hinv 0
        simp only [Nat.add_zero, holeStates, List.getD_cons_zero] at this
        change _ = ((holeStates T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c
          (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))).getD m none).getD c
        rw [this]
      have hκ : (fun m b => if h : m < 𝐤 then cs ⟨m, h⟩ b else 0) m ((rO T hreaders (c1RTailOf l₀ t₀ (lab z))
          ρ c (c1BuildK T hreaders dir topC ρ c (c1RTailOf l₀ t₀ (lab z))
            (fun m b => if h : m < 𝐤 then cs ⟨m, h⟩ b else 0) (m + 1) l).1).getD c) = (𝛋 z) ⟨m, hmk⟩ := by
        simp only [hmk, dite_true]
        rw [hst, hcs]
      refine ⟨?_, fun i hi => ?_⟩
      · change C1RItem.hole u pf _ _ :: _ = C1RItem.hole u pf _ _ :: _
        rw [hκ, ih1]
        simp only [c1HoleF, hmk, dite_true]
      · cases i with
        | zero =>
            change (_ :: _ : List (Fin r)).getD 0 0 = _
            rw [List.getD_cons_zero, hκ]
            simp only [Nat.add_zero, hmk, dite_true]
        | succ i =>
            change (_ :: _ : List (Fin r)).getD (i + 1) 0 = _
            rw [List.getD_cons_succ, ih2 i (by simp only [holeCountR] at hi; omega),
              show m + 1 + i = m + (i + 1) by omega]
  | .leg ws lab' tw :: l, m, hm, hinv, homeq => by
      obtain ⟨-, hom'⟩ := homeq
      obtain ⟨ih1, ih2⟩ := F.build cs hcs l m (by simpa [holeCountR] using hm) hinv hom'
      exact ⟨by change C1RItem.leg ws lab' tw :: _ = C1RItem.leg ws lab' tw :: _; rw [ih1],
        fun i hi => ih2 i (by simpa [holeCountR] using hi)⟩

/-- **The codes read off the codes of all the candidate keys by the chain are those of the keys of the discs of the
body at their stations**, where these do not vanish. -/
theorem SafeC1Facts.codesC
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) {z : Z} (hz : dom z) (ho : ∀ j, ok j ((𝐬𝐭 z) j))
    (hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0) (cs : Fin 𝐤 → Fin M.blocks → Fin r)
    (hcs : ∀ j, cs j ((𝐬𝐭 z) j) = code j ((𝐬𝐭 z) j) z) :
    c1CodesC T hreaders dir topC ρ c l₀ t₀ itemsL tailL (loc z) cs = 𝛋 z := by
  have hcnt := holeCountR_c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)
  have homeq := F.omEq hz ho hJ
  rw [F.itemsK_eq hz] at homeq
  obtain ⟨-, h2⟩ := F.build cs hcs _ 0 (by rw [Nat.zero_add, hcnt]) (fun i => by rw [Nat.zero_add]) homeq
  funext j
  unfold c1CodesC
  rw [← (F.hdec z hz).2.1, eraseHoles, c1BuildK_setHolesF, ← (F.hdec z hz).2.2, h2 j (by rw [hcnt]; exact j.isLt)]
  simp only [Nat.zero_add, j.isLt, dite_true]

/-- **The step of the recursion of the codes at a key of Rule 1** (the fact `hstep`): where the value does not
vanish, the values of the keys of the discs of the body at their stations do not vanish, and the value is a nonzero
multiple of the direction of the line computed by the chain from the codes of all the candidate keys inside. -/
theorem SafeC1Facts.step
    (F : SafeC1Facts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code ok) (hrange : ∀ z, dom z → lineDir L.K (val z) ∈ Set.range dir) {z : Z} (hz : dom z)
    (hne : val z ≠ 0) (cs : Fin 𝐤 → Fin M.blocks → Fin r)
    (hcs : ∀ j, cs j ((𝐬𝐭 z) j) = code j ((𝐬𝐭 z) j) z) :
    (∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0) ∧ ∃ a : L.K, a ≠ 0 ∧
      val z = a • dir (c1ChainLine ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf (loc z)
        cs) := by
  have hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0 := fun j h0 => hne (F.zero hz ⟨j, h0⟩)
  have ho := F.hvisit z hz hne
  refine ⟨hJ, ?_⟩
  choose a ha hav using fun j => F.hcode z hz j _ (ho j) (hJ j)
  set X := c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf (loc z) (𝛋 z)
    (fun j => dir ((𝛋 z) j)) with hX
  have hval' : val z = (∏ j, a j) • X := by
    rw [F.val_eq hz ho hJ, multilinear_smul_args _ _ _ a hav]
  have hp := prod_ne_zero_of ha
  have hl : lineDir L.K X ∈ Set.range dir := by
    have := hrange z hz
    rwa [hval', show lineDir L.K ((∏ j, a j) • X) = lineDir L.K X from
      (lineDir_eq_iff _ _).mpr (projectiveRay_smul_nonzero L.K _ hp X)] at this
  obtain ⟨c', hc', hX'⟩ := eq_smul_dir_dirCode (K := L.K) (dir := dir) hl
  refine ⟨(∏ j, a j) * c', mul_ne_zero hp hc', ?_⟩
  have hline : c1ChainLine ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf (loc z)
      cs = dirCode L.K dir X := by
    unfold c1ChainLine
    rw [F.codesC hz ho hJ cs hcs]
  rw [hline, hval', mul_smul, ← hX']

end Lifted


end SymPlGH.Paper.Section14Record
