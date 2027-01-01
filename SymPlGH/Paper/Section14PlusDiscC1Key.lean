module

public import SymPlGH.Paper.Section14PlusDiscC1Instance

/-!
# The pieces of a key of Rule 1 (Lemma 14.50, in the proof of Lemma 14.36)

At a key of Rule 1 with the facts of `Section14PlusDiscC1Hyps`, the value at a tuple is the map `c1Fm l κ` of the local
label `l` and the directions `κ` of the keys of the discs of its body at their stations (`c1Key_val`): the composite
step at the local matrix of `Λ'` at the labels of `l` after the map of the tree of the items of `l` with the lists and
left blocks of `κ` at their holes, where the condition `condOf l κ` holds, and zero otherwise. So the set of the tuples
of the domain at which the value does not vanish is the union over the good `(l, κ)` of the tuples with the local
label `l` at which every key of a disc of the body, at the station of the items of `(l, κ)`, does not vanish and has
the direction `κ` (`c1Key_given`).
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

/-- The list and the map of left blocks of the hole number `m` read off the directions `κ`: the top label of the
direction and the left block of its line. -/
def c1HoleF (κ : Fin 𝐤 → Fin r) (m : ℕ) : R.Perms × (Fin M.blocks → Option (Fin M.blocks)) :=
  if h : m < 𝐤 then (topC (κ ⟨m, h⟩), fun _ => rowBlock (dir (κ ⟨m, h⟩))) else (1, fun _ => none)

/-- **The items of a local label and directions**: the items of the local label with the lists and left blocks of the
directions at their holes. -/
def c1ItemsK (l : Λs) (κ : Fin 𝐤 → Fin r) : List 𝐈 :=
  setHolesF (c1HoleF dir topC l₀ t₀ κ) 0 (itemsL l)

/-- **The map of a key of Rule 1 at a local label and directions**: where the condition holds, the composite step at
the local matrix of `Λ'` at the labels of `l` after the map of the tree of the items of `(l, κ)`; zero otherwise. -/
def c1Fm (l : Λs) (κ : Fin 𝐤 → Fin r) : MultilinearMap (RingHom.id L.K) (fun _ : Fin 𝐤 => M.PRow) M.PRow :=
  if h : condOf l κ ∧ holeCountR (itemsL l) = 𝐤 then
    (compPL (M := M) (T.word (decodeArr S l₀ t₀).1 (leftLift T.σ (decodeArr S l₀ t₀).1 ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ Λ' (μΛF l) 1 1))).compMultilinearMap
      ((c1MapRedS ML T mat A readers hreaders
          (rTree T hreaders act (tailL l) ρ 1 1 c (c1ItemsK dir topC l₀ t₀ itemsL l κ))).2.domDomCongr
        (finCongr (by rw [c1MapRedS_rTree_fst, c1ItemsK, holeCountR_setHolesF, h.2])))
  else 0

/-- **The stations of the holes of the items of a local label and directions.** -/
def c1StK (l : Λs) (κ : Fin 𝐤 → Fin r) (j : Fin 𝐤) : Option (Fin M.blocks) :=
  (holeStates T hreaders (tailL l) ρ c (c1ItemsK dir topC l₀ t₀ itemsL l κ)).getD j none

/-- The value of a key of a disc of the body at a station, `0` at none. -/
def c1At {Z : Type} (innerV : Fin 𝐤 → Fin M.blocks → Z → M.PRow) (j : Fin 𝐤) (o : Option (Fin M.blocks)) (z : Z) :
    M.PRow :=
  o.elim 0 fun b => innerV j b z

variable {Z : Type} (dom : Z → Prop) (val : Z → M.PRow) (μΛ : Z → Expr.Labels R.Perms readers Λ') (kk : Z → R.Perms)
  (lab : Z → (decodeArr S l₀ t₀).2.2.Local readers R.Perms)
  (fill : Z → (decodeArr S l₀ t₀).2.2.Filling readers R.Perms) (loc : Z → Λs)
  (innerV : Fin 𝐤 → Fin M.blocks → Z → M.PRow) (innerTop : Fin 𝐤 → Z → R.Perms) (code : Fin 𝐤 → Fin M.blocks → Z → Fin r)

/-- The facts of a key of Rule 1 at the tuples. -/
structure C1KeyFacts : Prop where
  hval : ∀ z, dom z → val z = rule1Lam ML T mat A readers hreaders act ρ c Λ' (μΛ z) (kk z) (decodeArr S l₀ t₀).2.2
    (lab z) (c1Vals ML T mat A readers hreaders ρ c (decodeArr S l₀ t₀).2.2 (lab z) (fill z))
  hinner : C1InnerValsHyp ML T mat A hreaders dom ρ l₀ t₀ lab fill innerV
  htops : C1InnerTopsHyp (M := M) T hreaders dom ρ l₀ t₀ lab innerTop
  htopc : ∀ z, dom z → ∀ j b, innerV j b z ≠ 0 → topC (code j b z) = innerTop j z
  hcode : ∀ z, dom z → ∀ j b, innerV j b z ≠ 0 → ∃ a : L.K, a ≠ 0 ∧ innerV j b z = a • dir (code j b z)
  hdec : C1DecodeHyp (M := M) T hreaders dom ρ l₀ t₀ Λ' μΛ lab loc μΛF itemsL tailL
  hcond : C1CondIffHyp (laws := laws) T mat A hreaders act dom ρ c l₀ t₀ Λ' μΛ kk lab loc condOf innerV code

variable {ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc innerV
  innerTop code}

set_option hygiene false in
local notation "𝐬𝐭" z => c1HoleSts T hreaders ρ c l₀ t₀ (lab z)

theorem C1KeyFacts.zero
    (F : C1KeyFacts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code) {z : Z} (hz : dom z) (hj : ∃ j, innerV j ((𝐬𝐭 z) j) z = 0) : val z = 0 := by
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
theorem C1KeyFacts.omEq
    (F : C1KeyFacts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code) {z : Z} (hz : dom z) (hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0) :
    OmEq T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))
      (c1ItemsK dir topC l₀ t₀ itemsL (loc z) (𝛋 z)) := by
  unfold c1ItemsK
  rw [← (F.hdec z hz).2.1, eraseHoles, setHolesF_setHolesF]
  have hcnt := holeCountR_c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)
  refine omEq_setHolesF T hreaders _ ρ c _ 0 _ (fun i hi => ?_) (fun i hi b hb => ?_)
  · have hi' : i < 𝐤 := hcnt ▸ hi
    simp only [c1HoleF, Nat.zero_add, hi', dite_true]
    rw [F.htopc z hz ⟨i, hi'⟩ _ (hJ ⟨i, hi'⟩), F.htops z hz ⟨i, hi'⟩]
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
    obtain ⟨a, ha, he⟩ := F.hcode z hz ⟨i, hi'⟩ b hne
    rw [F.hinner z hz, c1HoleRows_getD] at he hne
    have := holeRowsL_block ML T mat A hreaders ρ l₀ t₀ (lab z) (fill z) i b a _ hne ha he
    rw [← this]
    simp only [hst]

/-- **The value of a key of Rule 1 is the map of its local label and directions** at the values of the keys of the
discs of its body at their stations, where these do not vanish. -/
theorem C1KeyFacts.val_eq
    (F : C1KeyFacts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code) {z : Z} (hz : dom z) (hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0) :
    val z = c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf (loc z) (𝛋 z)
      (fun j => innerV j ((𝐬𝐭 z) j) z) := by
  have hcnt : holeCountR (itemsL (loc z)) = 𝐤 := by
    rw [← (F.hdec z hz).2.1, eraseHoles, holeCountR_setHolesF, holeCountR_c1RItems]
  rw [F.hval z hz]
  by_cases hc : c1Cond (laws := laws) T mat A act ρ l₀ t₀ Λ' μΛ kk lab z
  · have hco : condOf (loc z) (𝛋 z) := (F.hcond z hz hJ).mp hc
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
        (omEq_rTree T hreaders act _ ρ c 1 1 _ _ (F.omEq hz hJ)).2.2, (F.hdec z hz).2.2]
    rw [sigma_domDomCongr _ _ hsig (by rw [c1MapRedS_rTree_fst, c1ItemsK, holeCountR_setHolesF, hcnt]),
      c1Vals_decodeArr]
    simp only [MultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    rw [F.hinner z hz]
  · have hco : ¬ condOf (loc z) (𝛋 z) := fun h => hc ((F.hcond z hz hJ).mpr h)
    have hc' := hc
    unfold c1Cond at hc'
    unfold rule1Lam
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc')]
    unfold c1Fm
    split_ifs with h
    · exact absurd h.1 hco
    · rfl

theorem C1KeyFacts.itemsK_eq
    (F : C1KeyFacts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code) {z : Z} (hz : dom z) (κ : Fin 𝐤 → Fin r) :
    c1ItemsK dir topC l₀ t₀ itemsL (loc z) κ =
      setHolesF (c1HoleF dir topC l₀ t₀ κ) 0 (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)) := by
  unfold c1ItemsK
  rw [← (F.hdec z hz).2.1, eraseHoles, setHolesF_setHolesF]

/-- The map of a local label and directions vanishes where the map of the tree of its items does. -/
theorem c1Fm_eq_zero_of {l : Λs} {κ : Fin 𝐤 → Fin r}
    (h0 : (c1MapRedS ML T mat A readers hreaders
      (rTree T hreaders act (tailL l) ρ 1 1 c (c1ItemsK dir topC l₀ t₀ itemsL l κ))).2 = 0) :
    c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf l κ = 0 := by
  unfold c1Fm
  split_ifs with h
  · ext x
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply, h0,
      zero_apply, map_zero]
  · rfl

/-- **The set of the nonzero values of a key of Rule 1 is the union of its pieces**: the tuples of the domain with
local label `l` at which the key of every disc of the body, at the station of the items of `(l, κ)`, does not vanish
and has the direction `κ`, over the good `(l, κ)`. -/
theorem C1KeyFacts.given
    (F : C1KeyFacts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code) (z : Z) :
    (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ (l : Λs) (κ : Fin 𝐤 → Fin r),
      (c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf l κ fun j => dir (κ j)) ≠ 0 ∧
        loc z = l ∧ ∀ j, c1At l₀ t₀ innerV j (c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL l κ j) z ≠ 0 ∧
          code j ((c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL l κ j).getD c) z = κ j := by
  have hcnt := holeCountR_c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)
  constructor
  · rintro ⟨hz, hne⟩
    have hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0 := fun j h0 => hne (F.zero hz ⟨j, h0⟩)
    have hv := F.val_eq hz hJ
    choose a ha hav using fun j => F.hcode z hz j _ (hJ j)
    refine ⟨hz, loc z, 𝛋 z, ?_, rfl, fun j => ?_⟩
    · intro h0
      apply hne
      rw [hv, multilinear_smul_args _ _ _ a hav, h0, smul_zero]
    · have hX : (c1MapRedS ML T mat A readers hreaders (rTree T hreaders act (tailL (loc z)) ρ 1 1 c
          (c1ItemsK dir topC l₀ t₀ itemsL (loc z) (𝛋 z)))).2 ≠ 0 := by
        intro h0
        apply hne
        rw [hv, c1Fm_eq_zero_of h0]
        rfl
      have hnn := holeStates_ne_none ML T mat A hreaders act _ ρ 1 1 c _ hX
      have hlen : (j : ℕ) < (holeStates T hreaders (tailL (loc z)) ρ c
          (c1ItemsK dir topC l₀ t₀ itemsL (loc z) (𝛋 z))).length := by
        rw [holeStates_length, c1ItemsK, holeCountR_setHolesF, ← (F.hdec z hz).2.1, eraseHoles,
          holeCountR_setHolesF, hcnt]
        exact j.isLt
      have hmem := List.getElem_mem hlen
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hnn _ hmem)
      have hsk : c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL (loc z) (𝛋 z) j = some b := by
        unfold c1StK
        rw [List.getD_eq_getElem _ _ hlen, hb]
      have hst : (𝐬𝐭 z) j = b := by
        rw [c1HoleSts_getD, omEq_holeStates T hreaders _ ρ c _ _ (F.omEq hz hJ),
          (F.hdec z hz).2.2]
        change ((c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL (loc z) (𝛋 z) j)).getD c = b
        rw [hsk]
        rfl
      rw [hsk]
      refine ⟨?_, ?_⟩
      · change innerV j b z ≠ 0
        rw [← hst]
        exact hJ j
      · change code j b z = code j ((𝐬𝐭 z) j) z
        rw [hst]
  · rintro ⟨hz, l, κ, hgood, rfl, hv⟩
    refine ⟨hz, ?_⟩
    have hsome : ∀ j, ∃ b, c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL (loc z) κ j = some b := by
      intro j
      cases h : c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL (loc z) κ j with
      | none => exact absurd (by rw [h]; rfl) (hv j).1
      | some b => exact ⟨b, rfl⟩
    choose bs hbs using hsome
    have hvb : ∀ j, innerV j (bs j) z ≠ 0 ∧ code j (bs j) z = κ j := fun j => by
      have := hv j
      rw [hbs j] at this
      exact this
    have hsk : ∀ j : Fin 𝐤, (holeStates T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c
        (setHolesF (c1HoleF dir topC l₀ t₀ κ) 0 (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)))).getD j none =
          some (bs j) := fun j => by
      rw [← hbs j, c1StK, F.itemsK_eq hz, (F.hdec z hz).2.2]
    have hom' : OmEq' T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))
        (setHolesF (c1HoleF dir topC l₀ t₀ κ) 0 (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))) := by
      refine omEq'_setHolesF T hreaders _ ρ c _ 0 _ (fun i hi => ?_) (fun i hi b hb => ?_)
      · have hi' : i < 𝐤 := hcnt ▸ hi
        simp only [c1HoleF, Nat.zero_add, hi', dite_true]
        rw [← (hvb ⟨i, hi'⟩).2, F.htopc z hz ⟨i, hi'⟩ _ (hvb ⟨i, hi'⟩).1, F.htops z hz ⟨i, hi'⟩]
      · have hi' : i < 𝐤 := hcnt ▸ hi
        simp only [c1HoleF, Nat.zero_add, hi', dite_true]
        have hb' : b = bs ⟨i, hi'⟩ := by
          have := hsk ⟨i, hi'⟩
          rw [show ((⟨i, hi'⟩ : Fin 𝐤) : ℕ) = i from rfl, hb] at this
          exact Option.some.inj this
        subst hb'
        obtain ⟨hne, hk⟩ := hvb ⟨i, hi'⟩
        obtain ⟨a, ha, he⟩ := F.hcode z hz ⟨i, hi'⟩ _ hne
        rw [hk] at he
        rw [F.hinner z hz, c1HoleRows_getD] at he hne
        exact (holeRowsL_block ML T mat A hreaders ρ l₀ t₀ (lab z) (fill z) i _ a _ hne ha he).symm
    have homeq := omEq_of_omEq' T hreaders _ ρ c _ _ hom'
    have hst : ∀ j, (𝐬𝐭 z) j = bs j := fun j => by
      rw [c1HoleSts_getD, omEq_holeStates T hreaders _ ρ c _ _ homeq, hsk j]
      rfl
    have hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0 := fun j => by rw [hst j]; exact (hvb j).1
    have hκ : (𝛋 z) = κ := funext fun j => by
      rw [hst j]; exact (hvb j).2
    choose a ha hav using fun j => F.hcode z hz j _ (hJ j)
    rw [F.val_eq hz hJ, hκ, multilinear_smul_args _ (fun j => innerV j ((𝐬𝐭 z) j) z) (fun j => dir (κ j)) a
      (fun j => by rw [hav j]; exact congrArg (fun k => a j • dir k) (congrFun hκ j))]
    exact smul_ne_zero (prod_ne_zero_of ha) hgood

/-- The stations of the items of a good local label and directions are all there. -/
theorem c1StK_ne_none {l : Λs} {κ : Fin 𝐤 → Fin r}
    (hgood : (c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf l κ fun j => dir (κ j)) ≠ 0)
    (j : Fin 𝐤) : c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL l κ j ≠ none := by
  have hX : (c1MapRedS ML T mat A readers hreaders
      (rTree T hreaders act (tailL l) ρ 1 1 c (c1ItemsK dir topC l₀ t₀ itemsL l κ))).2 ≠ 0 := by
    intro h0
    apply hgood
    rw [c1Fm_eq_zero_of h0]
    rfl
  have hcnt : holeCountR (itemsL l) = 𝐤 := by
    by_contra h
    apply hgood
    unfold c1Fm
    rw [dite_eq_right_of_eq_false (eq_false fun h' => h h'.2)]
    rfl
  have hlen : (j : ℕ) < (holeStates T hreaders (tailL l) ρ c (c1ItemsK dir topC l₀ t₀ itemsL l κ)).length := by
    rw [holeStates_length, c1ItemsK, holeCountR_setHolesF, hcnt]
    exact j.isLt
  unfold c1StK
  rw [List.getD_eq_getElem _ _ hlen]
  exact holeStates_ne_none ML T mat A hreaders act _ ρ 1 1 c _ hX _ (List.getElem_mem hlen)

variable (ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf) in
/-- **The pieces of a key of Rule 1**: for every good local label and directions `(l, κ)`, the index of the relation of
the local label `l` and the indices of the relations of the directions `κ j` of the keys of the discs of the body at
the stations of the items of `(l, κ)`. -/
def c1KeyPieces [Fintype Λs] (idxL : Λs → ℕ) (idxD : Fin 𝐤 → Fin M.blocks → Fin r → ℕ) : List (List ℕ × List ℕ) :=
  (((Finset.univ : Finset (Λs × (Fin 𝐤 → Fin r))).toList.filter fun p =>
      decide ((c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf p.1 p.2
        fun j => dir (p.2 j)) ≠ 0)).map fun p =>
    ([], idxL p.1 :: List.ofFn fun j =>
      idxD j ((c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL p.1 p.2 j).getD c) (p.2 j)))

variable (ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf) in
theorem mem_c1KeyPieces [Fintype Λs] (idxL : Λs → ℕ) (idxD : Fin 𝐤 → Fin M.blocks → Fin r → ℕ)
    (pc : List ℕ × List ℕ) :
    pc ∈ c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf idxL idxD ↔
      ∃ (l : Λs) (κ : Fin 𝐤 → Fin r),
        (c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf l κ fun j => dir (κ j)) ≠ 0 ∧
        pc = ([], idxL l :: List.ofFn fun j =>
          idxD j ((c1StK T hreaders dir topC ρ c l₀ t₀ itemsL tailL l κ j).getD c) (κ j)) := by
  simp only [c1KeyPieces, List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
    decide_eq_true_eq, Prod.exists]
  exact ⟨fun ⟨l, κ, h, e⟩ => ⟨l, κ, h, e.symm⟩, fun ⟨l, κ, h, e⟩ => ⟨l, κ, h, e.symm⟩⟩

/-- **The fact `hgiven` of a key of Rule 1**: the set of the nonzero values is the union of its pieces, when the
relation `Rl (idxL l)` is the set of the tuples of the domain with local label `l` and `Rl (idxD j b κ)` the set of
the tuples of the domain at which the key of the disc `j` of the body at the station `b` does not vanish and has the
direction `κ`. -/
theorem C1KeyFacts.pieces [Fintype Λs]
    (F : C1KeyFacts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code) (Rl : ℕ → Z → Prop) (idxL : Λs → ℕ) (idxD : Fin 𝐤 → Fin M.blocks → Fin r → ℕ)
    (hL : ∀ l z, Rl (idxL l) z ↔ dom z ∧ loc z = l)
    (hD : ∀ j b κ z, Rl (idxD j b κ) z ↔ dom z ∧ innerV j b z ≠ 0 ∧ code j b z = κ) (z : Z) :
    (dom z ∧ val z ≠ 0) ↔ dom z ∧
      ∃ pc ∈ c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf idxL idxD,
        ∀ i ∈ pc.2, Rl i z := by
  rw [F.given z]
  refine and_congr_right fun hz => ⟨?_, ?_⟩
  · rintro ⟨l, κ, hgood, hl, hv⟩
    refine ⟨_, (mem_c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf idxL idxD
      _).mpr ⟨l, κ, hgood, rfl⟩, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (hL l z).mpr ⟨hz, hl⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (c1StK_ne_none hgood j)
      have h1 := (hv j).1
      have h2 := (hv j).2
      rw [hb] at h1 h2
      rw [hb]
      exact (hD _ _ _ z).mpr ⟨hz, h1, h2⟩
  · rintro ⟨pc, hpc, hall⟩
    obtain ⟨l, κ, hgood, rfl⟩ :=
      (mem_c1KeyPieces ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf idxL idxD _).mp hpc
    refine ⟨l, κ, hgood, ((hL l z).mp (hall _ List.mem_cons_self)).2, fun j => ?_⟩
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (c1StK_ne_none hgood j)
    have := (hD _ _ _ z).mp (hall _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    rw [hb] at this ⊢
    exact ⟨this.2.1, this.2.2⟩

/-! ## The code of the line of a key of Rule 1 from the codes of all the candidate keys inside -/

variable (T hreaders dir topC ρ c) in
/-- **The chain of the stations from the codes of all the candidate keys inside**, from the right: at every hole the
station is the left block of the items to its right at `c`, the code is that of the candidate key at that station, and
the hole gets the list and the left block of that code. -/
def c1BuildK (tl : 𝐓𝐥) (cs : ℕ → Fin M.blocks → Fin r) : ℕ → List 𝐈 → List 𝐈 × List (Fin r)
  | _, [] => ([], [])
  | m, .hole u pf _ _ :: l =>
      (.hole u pf (topC (cs m ((rO T hreaders tl ρ c (c1BuildK tl cs (m + 1) l).1).getD c)))
          (fun _ => rowBlock (dir (cs m ((rO T hreaders tl ρ c (c1BuildK tl cs (m + 1) l).1).getD c)))) ::
        (c1BuildK tl cs (m + 1) l).1,
        cs m ((rO T hreaders tl ρ c (c1BuildK tl cs (m + 1) l).1).getD c) :: (c1BuildK tl cs (m + 1) l).2)
  | m, .leg ws lab tw :: l => (.leg ws lab tw :: (c1BuildK tl cs m l).1, (c1BuildK tl cs m l).2)

theorem c1BuildK_setHolesF (tl : 𝐓𝐥) (cs : ℕ → Fin M.blocks → Fin r)
    (g : ℕ → R.Perms × (Fin M.blocks → Option (Fin M.blocks))) : ∀ (m m' : ℕ) (xs : List 𝐈),
    c1BuildK T hreaders dir topC ρ c tl cs m (setHolesF g m' xs) = c1BuildK T hreaders dir topC ρ c tl cs m xs
  | _, _, [] => rfl
  | m, m', .hole _ _ _ _ :: l => by
      simp only [setHolesF, c1BuildK, c1BuildK_setHolesF tl cs g (m + 1) (m' + 1) l]
  | m, m', .leg _ _ _ :: l => by
      simp only [setHolesF, c1BuildK, c1BuildK_setHolesF tl cs g m m' l]

variable [NeZero r]

variable (T hreaders dir topC ρ c l₀ t₀ itemsL tailL) in
/-- **The codes of the keys of the discs of the body at their stations read off the codes of all the candidate keys
inside** by the chain. -/
def c1CodesC (l : Λs) (cs : Fin 𝐤 → Fin M.blocks → Fin r) (j : Fin 𝐤) : Fin r :=
  (c1BuildK T hreaders dir topC ρ c (tailL l) (fun m b => if h : m < 𝐤 then cs ⟨m, h⟩ b else 0) 0 (itemsL l)).2.getD j 0

variable (ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf) in
/-- **The code of the line of the value of a key of Rule 1** from the codes of all the candidate keys inside: the code
of the line of its map at the directions of the codes read off by the chain (the table `out` of the recursion of the
codes). -/
def c1ChainLine (l : Λs) (cs : Fin 𝐤 → Fin M.blocks → Fin r) : Fin r :=
  dirCode L.K dir (c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf l
    (c1CodesC T hreaders dir topC ρ c l₀ t₀ itemsL tailL l cs)
    fun j => dir (c1CodesC T hreaders dir topC ρ c l₀ t₀ itemsL tailL l cs j))

/-- The chain of the codes at a tuple reads the codes of the keys of the discs of the body at their stations. -/
theorem C1KeyFacts.build
    (F : C1KeyFacts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code) {z : Z} (hz : dom z) (hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0) :
    ∀ (xs : List 𝐈) (m : ℕ), m + holeCountR xs = 𝐤 →
      (∀ i, (holeStates T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c
        (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))).getD (m + i) none =
          (holeStates T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c xs).getD i none) →
      OmEq T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c xs (setHolesF (c1HoleF dir topC l₀ t₀ (𝛋 z)) m xs) →
      (c1BuildK T hreaders dir topC ρ c (c1RTailOf l₀ t₀ (lab z))
          (fun m b => if h : m < 𝐤 then code ⟨m, h⟩ b z else 0) m xs).1 =
          setHolesF (c1HoleF dir topC l₀ t₀ (𝛋 z)) m xs ∧
        ∀ i, i < holeCountR xs → (c1BuildK T hreaders dir topC ρ c (c1RTailOf l₀ t₀ (lab z))
          (fun m b => if h : m < 𝐤 then code ⟨m, h⟩ b z else 0) m xs).2.getD i 0 =
            (if h : m + i < 𝐤 then (𝛋 z) ⟨m + i, h⟩ else 0)
  | [], _, _, _, _ => ⟨rfl, fun i hi => absurd hi (by simp [holeCountR])⟩
  | .hole u pf g om :: l, m, hm, hinv, homeq => by
      have hm' : m + 1 + holeCountR l = 𝐤 := by simp only [holeCountR] at hm; omega
      have hmk : m < 𝐤 := by simp only [holeCountR] at hm; omega
      obtain ⟨-, -, -, -, hom'⟩ := homeq
      obtain ⟨ih1, ih2⟩ := F.build hz hJ l (m + 1) hm' (fun i => by
        have := hinv (i + 1)
        simpa [holeStates, show m + (i + 1) = m + 1 + i by omega] using this) hom'
      have hst : (rO T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c (c1BuildK T hreaders dir topC ρ c
          (c1RTailOf l₀ t₀ (lab z)) (fun m b => if h : m < 𝐤 then code ⟨m, h⟩ b z else 0) (m + 1) l).1).getD c =
          (𝐬𝐭 z) ⟨m, hmk⟩ := by
        rw [ih1, ← (omEq_rTree T hreaders act _ ρ c 1 1 _ _ hom').1, c1HoleSts_getD]
        have := hinv 0
        simp only [Nat.add_zero, holeStates, List.getD_cons_zero] at this
        change _ = ((holeStates T hreaders (c1RTailOf l₀ t₀ (lab z)) ρ c
          (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z))).getD m none).getD c
        rw [this]
      have hκ : (fun m b => if h : m < 𝐤 then code ⟨m, h⟩ b z else 0) m ((rO T hreaders (c1RTailOf l₀ t₀ (lab z))
          ρ c (c1BuildK T hreaders dir topC ρ c (c1RTailOf l₀ t₀ (lab z))
            (fun m b => if h : m < 𝐤 then code ⟨m, h⟩ b z else 0) (m + 1) l).1).getD c) = (𝛋 z) ⟨m, hmk⟩ := by
        simp only [hmk, dite_true]
        rw [hst]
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
      obtain ⟨ih1, ih2⟩ := F.build hz hJ l m (by simpa [holeCountR] using hm) hinv hom'
      exact ⟨by change C1RItem.leg ws lab' tw :: _ = C1RItem.leg ws lab' tw :: _; rw [ih1],
        fun i hi => ih2 i (by simpa [holeCountR] using hi)⟩

/-- **The codes read off the codes of all the candidate keys by the chain are those of the keys of the discs of the
body at their stations**, where these do not vanish. -/
theorem C1KeyFacts.codesC
    (F : C1KeyFacts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code) {z : Z} (hz : dom z) (hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0) :
    c1CodesC T hreaders dir topC ρ c l₀ t₀ itemsL tailL (loc z) (fun j b => code j b z) = 𝛋 z := by
  have hcnt := holeCountR_c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)
  have homeq := F.omEq hz hJ
  rw [F.itemsK_eq hz] at homeq
  obtain ⟨-, h2⟩ := F.build hz hJ _ 0 (by rw [Nat.zero_add, hcnt]) (fun i => by rw [Nat.zero_add]) homeq
  funext j
  unfold c1CodesC
  rw [← (F.hdec z hz).2.1, eraseHoles, c1BuildK_setHolesF, ← (F.hdec z hz).2.2, h2 j (by rw [hcnt]; exact j.isLt)]
  simp only [Nat.zero_add, j.isLt, dite_true]

/-- **The step of the recursion of the codes at a key of Rule 1** (the fact `hstep`): where the value does not
vanish, the values of the keys of the discs of the body at their stations do not vanish, and the value is a nonzero
multiple of the direction of the line computed by the chain from the codes of all the candidate keys inside. -/
theorem C1KeyFacts.step
    (F : C1KeyFacts ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf dom val μΛ kk lab fill loc
      innerV innerTop code) (hrange : ∀ z, dom z → lineDir L.K (val z) ∈ Set.range dir) {z : Z} (hz : dom z)
    (hne : val z ≠ 0) :
    (∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0) ∧ ∃ a : L.K, a ≠ 0 ∧
      val z = a • dir (c1ChainLine ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf (loc z)
        fun j b => code j b z) := by
  have hJ : ∀ j, innerV j ((𝐬𝐭 z) j) z ≠ 0 := fun j h0 => hne (F.zero hz ⟨j, h0⟩)
  refine ⟨hJ, ?_⟩
  choose a ha hav using fun j => F.hcode z hz j _ (hJ j)
  set X := c1Fm ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf (loc z) (𝛋 z)
    (fun j => dir ((𝛋 z) j)) with hX
  have hval' : val z = (∏ j, a j) • X := by
    rw [F.val_eq hz hJ, multilinear_smul_args _ _ _ a hav]
  have hp := prod_ne_zero_of ha
  have hl : lineDir L.K X ∈ Set.range dir := by
    have := hrange z hz
    rwa [hval', show lineDir L.K ((∏ j, a j) • X) = lineDir L.K X from
      (lineDir_eq_iff _ _).mpr (projectiveRay_smul_nonzero L.K _ hp X)] at this
  obtain ⟨c', hc', hX'⟩ := eq_smul_dir_dirCode (K := L.K) (dir := dir) hl
  refine ⟨(∏ j, a j) * c', mul_ne_zero hp hc', ?_⟩
  have hline : c1ChainLine ML T mat A hreaders act dir topC ρ c l₀ t₀ Λ' μΛF itemsL tailL condOf (loc z)
      (fun j b => code j b z) = dirCode L.K dir X := by
    unfold c1ChainLine
    rw [F.codesC hz hJ]
  rw [hline, hval', mul_smul, ← hX']

end Lifted

end SymPlGH.Paper.Section14Record
