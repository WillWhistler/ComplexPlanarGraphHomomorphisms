module

public import SymPlGH.Paper.IsingTorus.Torus
public import SymPlGH.Problem.Actual.ActualCrossTorus
public import SymPlGH.Problem.Actual.ActualCrossConstant

/-!
# Finite lists of algebraic points of the Ising torus are insertable

Let `D` be a phased block and `(s,t)` an ordered pair of shores. The Ising
torus `isingTorus D s t Qbar` is cut out by the relations with coordinate sum
zero that are roots of unity on the zero-free binary gadget values.

* `exists_isingTorusListQuery`: every finite list of algebraic points of the
  Ising torus is insertable (Lemma 21.2, third assertion). The language that
  carries the original edge and finitely many gadget values from shore `s` to
  shore `t` is extended, over one exact finite extension of the field, by one
  table for each point of the list, placed from shore `s` to shore `t`; the
  extended language still has a costed reduction to the problem of the block.

The general step is `exists_fixedFieldScaledTorusPointQuery`: a target that
satisfies the relations of coordinate sum zero of finitely many available
source labels is a scalar multiple of a product of characters of the sources,
and the scalar is paid by a label whose entries at the target positions are
nonzero, through the product maps of a table constant on its support.
`exists_fixedFieldScaledTorusListQuery` iterates it over a finite list.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant SymPlGH
open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

section General

variable {Q W I : Type} [Fintype I] {q b u dt a : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

private theorem torusCharacter_constant {J G : Type*} [Fintype J] [CommGroup G] (e : J → ℤ)
    (z : G) : torusCharacter e (fun _ => z) = z ^ (∑ i, e i) := by
  change (∏ i, z ^ e i) = z ^ (∑ i, e i)
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp
  | @insert i S missing ih =>
      rw [Finset.prod_insert missing, Finset.sum_insert missing, zpow_add, ih]

/-- The table equal to `k` on the support of `A` and zero off it has product
maps from `A`: products of equally many nonzero entries of `A` go to the same
power of `k`. -/
theorem hasProductMaps_supportConstant {J K : Type} [Field K] (A : J → K) (k : K) :
    HasProductMaps A (fun i => if A i = 0 then 0 else k) := by
  apply hasProductMaps_of_compatible
  have read (zs : List J) (live : ∀ i ∈ zs, A i ≠ 0) :
      (zs.map fun i => if A i = 0 then 0 else k).prod = k ^ zs.length := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
        have hz : A z ≠ 0 := live z List.mem_cons_self
        rw [List.map_cons, List.prod_cons, ih (fun i hi => live i (List.mem_cons_of_mem z hi)),
          List.length_cons, pow_succ, mul_comm]
        simp only [hz, ↓reduceIte]
  intro xs ys length hx hy _
  rw [read xs hx, read ys hy, length]

private theorem appendFamily_old_apply {K : Type} {n r p : ℕ}
    (G : Fin n → Matrix (Fin p) (Fin p) K) (H : Fin r → Matrix (Fin p) (Fin p) K) (i : Fin n)
    (x y : Fin p) : appendFamily G H (Fin.castAdd r i) x y = G i x y :=
  congrFun (congrFun (appendFamily_old G H i) x) y

private theorem appendFamily_new_apply {K : Type} {n r p : ℕ}
    (G : Fin n → Matrix (Fin p) (Fin p) K) (H : Fin r → Matrix (Fin p) (Fin p) K) (i : Fin r)
    (x y : Fin p) : appendFamily G H (Fin.natAdd n i) x y = H i x y :=
  congrFun (congrFun (appendFamily_new G H i) x) y

private def domainProductQueryCongr {K : Type} [Field K] [Algebra ℚ K] {dim bt ut : ℕ}
    (basis : Module.Basis (Fin dim) ℚ K) {M M' : Fin bt → Matrix (Fin q) (Fin q) K}
    (U : Fin ut → Fin q → K) (w : Fin q → K) (Ds : Fin dt → Set (Fin q))
    {B B' : Fin bt → Fin dt → Fin dt → Prop} (T : Fin ut → Fin dt → Prop)
    (hM : M = M') (hB : B = B')
    (h : DomainProductQuery basis M U w Ds B T qbits wbits oracle) :
    DomainProductQuery basis M' U w Ds B' T qbits wbits oracle := hM ▸ hB ▸ h

private theorem two_units_not_isOfFinOrder :
    ¬ IsOfFinOrder (Units.mk0 (2 : Qbar) two_ne_zero) := by
  intro finite
  obtain ⟨m, hm, pow⟩ := finite.exists_pow_eq_one
  have h := congrArg (fun x : Qbarˣ => (x : Qbar)) pow
  change (2 : Qbar) ^ m = 1 at h
  have h' : ((2 ^ m : ℕ) : Qbar) = ((1 : ℕ) : Qbar) := by push_cast; exact h
  rw [Nat.cast_inj] at h'
  exact (Nat.one_lt_pow hm.ne' (by norm_num : 1 < 2)).ne' h'

/-- **Paying a point of a torus with coordinate-sum-zero relations.** Let a
finite slice `I` of positions be given, with finitely many source labels of an
available typed language, read on the slice. A target on the slice that
satisfies every Laurent relation of coordinate sum zero holding on all the
sources can be appended to the language, over one exact extension of its
field, provided some label (`unit`) is placed wherever the target is and has
no zero entry on the slice. -/
theorem exists_fixedFieldScaledTorusPointQuery
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (w : Fin q → F.K) (Ds : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin a → Fin b) (unit : Fin b) (allowed : Fin dt → Fin dt → Prop)
    (places : ∀ k x y, allowed x y → B (old k) x y)
    (unitPlaces : ∀ x y, allowed x y → B unit x y)
    (left right : I → Fin q) (unitLive : ∀ i, M unit (left i) (right i) ≠ 0)
    (source : Fin a → I → Qbarˣ) (target : I → Qbarˣ)
    (source_read : ∀ k i, (source k i : Qbar) = F.intoQbar (M (old k) (left i) (right i)))
    (relations : ∀ e : I → ℤ, ∑ i, e i = 0 → (∀ k, torusCharacter e (source k) = 1) →
      torusCharacter e target = 1)
    (access : DomainProductQuery F.planarHomBasis M U w Ds B T qbits wbits oracle) :
    ∃ (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
      (result : Matrix (Fin q) (Fin q) E.K),
      (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
      (∀ i, E.intoQbar (result (left i) (right i)) = (target i : Qbar)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis
        (appendOne (fun k x y => embed (M k x y)) result)
        (fun k x => embed (U k x)) (fun x => embed (w x)) Ds
        (appendOne B allowed) T qbits wbits oracle) := by
  let two : Qbarˣ := Units.mk0 (2 : Qbar) two_ne_zero
  let sources : Fin (a+1) → I → Qbarˣ := Fin.cons (fun _ => two) source
  have relations' (e : I → ℤ) (all : ∀ j, torusCharacter e (sources j) = 1) :
      torusCharacter e target = 1 := by
    refine relations e ?_ (fun k => all k.succ)
    have h : torusCharacter e (fun _ => two) = 1 := all 0
    rw [torusCharacter_constant] at h
    exact (injective_zpow_iff_not_isOfFinOrder.mpr two_units_not_isOfFinOrder)
      (h.trans (zpow_zero two).symm)
  obtain ⟨ψ, product⟩ := exists_torusCharacterFactors_of_algebraicClosure sources target relations'
  let scale : Qbar := (ψ 0 two : Qbar)
  let value (k : Fin a) (x y : Fin q) : Qbar :=
    zeroExtendedUnitCharacter (ψ k.succ) (F.intoQbar (M (old k) x y))
  let constants : Finset Qbar := insert scale
    (Finset.univ.image (fun p : Fin a × Fin q × Fin q => value p.1 p.2.1 p.2.2))
  let E := F.extendFiniteQbarConstants constants
  let embed : F.K →ₐ[ℚ] E.K := F.intoExtendedQbarField constants
  let scaleE : E.K := ⟨scale, F.constant_mem_extendedQbarField constants _
    (Finset.mem_insert_self _ _)⟩
  let Nsrc (k : Fin a) (x y : Fin q) : E.K :=
    ⟨value k x y, F.constant_mem_extendedQbarField constants _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(k,x,y), Finset.mem_univ _, rfl⟩))⟩
  let M' (k : Fin b) (x y : Fin q) := embed (M k x y)
  let Nunit : Matrix (Fin q) (Fin q) E.K := fun x y => if M' unit x y = 0 then 0 else scaleE
  let N : Fin (a+1) → Matrix (Fin q) (Fin q) E.K := Fin.cons Nunit Nsrc
  let old' : Fin (a+1) → Fin b := Fin.cons unit old
  have places' (j : Fin (a+1)) (x y : Fin dt) (h : allowed x y) : B (old' j) x y := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact unitPlaces x y h
    · exact places k x y h
  have zero (j : Fin (a+1)) (x y : Fin q) (he : M' (old' j) x y = 0) : N j x y = 0 := by
    revert he
    refine Fin.cases (fun he => ?_) (fun k he => ?_) j
    · have he' : M' unit x y = 0 := he
      change (if M' unit x y = 0 then 0 else scaleE) = 0
      simp only [he', ↓reduceIte]
    · apply E.intoQbar.injective
      change zeroExtendedUnitCharacter (ψ k.succ) (F.intoQbar (M (old k) x y)) = E.intoQbar 0
      have vanished : M (old k) x y = 0 := embed.injective (he.trans (map_zero embed).symm)
      rw [vanished, map_zero, map_zero, map_zero]
  have compatible (j : Fin (a+1)) :
      HasProductMaps (fun p : Fin q × Fin q => M' (old' j) p.1 p.2) (fun p => N j p.1 p.2) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hasProductMaps_supportConstant (fun p : Fin q × Fin q => M' unit p.1 p.2) scaleE
    · exact hasProductMaps_of_embedded_monoidWithZeroHom E.intoQbar _ _
        (zeroExtendedUnitCharacter (ψ k.succ)) (fun _ => rfl)
  have source' := access.comp (domainFieldMapStructuredFiniteQuery F.planarHomBasis
    E.planarHomBasis embed M U w Ds B T)
  refine ⟨E, embed, fun x y => ∏ j, N j x y, fun _ => rfl, fun i => ?_,
    ⟨domainAppendSpecializedProductStructuredFiniteQuery E.planarHomBasis
      M' _ _ Ds B T N old' allowed places' zero compatible source'⟩⟩
  have unitRead : E.intoQbar (N 0 (left i) (right i)) = scale := by
    have live : M' unit (left i) (right i) ≠ 0 := (map_ne_zero embed).mpr (unitLive i)
    change E.intoQbar (if M' unit (left i) (right i) = 0 then 0 else scaleE) = scale
    simp only [live, ↓reduceIte]
    rfl
  have srcRead (k : Fin a) : E.intoQbar (N k.succ (left i) (right i)) =
      (ψ k.succ (source k i) : Qbar) := by
    change zeroExtendedUnitCharacter (ψ k.succ) (F.intoQbar (M (old k) (left i) (right i))) = _
    rw [← source_read]
    exact zeroExtendedUnitCharacter_unit (ψ k.succ) (source k i)
  have targetRead := congrArg (Units.coeHom Qbar) (product i)
  rw [map_prod, Fin.prod_univ_succ] at targetRead
  change (target i : Qbar) = (ψ 0 two : Qbar) * ∏ k : Fin a, (ψ k.succ (source k i) : Qbar)
    at targetRead
  rw [map_prod, Fin.prod_univ_succ, unitRead, targetRead]
  exact congrArg (scale * ·) (Finset.prod_congr rfl fun k _ => srcRead k)

/-- **Paying a finite list of points.** Under the hypotheses of
`exists_fixedFieldScaledTorusPointQuery`, any finite list of targets, each
satisfying the relations of coordinate sum zero of the sources, can be
appended together, over one exact extension of the field. -/
theorem exists_fixedFieldScaledTorusListQuery (m : ℕ)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (w : Fin q → F.K) (Ds : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin a → Fin b) (unit : Fin b) (allowed : Fin dt → Fin dt → Prop)
    (places : ∀ k x y, allowed x y → B (old k) x y)
    (unitPlaces : ∀ x y, allowed x y → B unit x y)
    (left right : I → Fin q) (unitLive : ∀ i, M unit (left i) (right i) ≠ 0)
    (source : Fin a → I → Qbarˣ) (targets : Fin m → I → Qbarˣ)
    (source_read : ∀ k i, (source k i : Qbar) = F.intoQbar (M (old k) (left i) (right i)))
    (relations : ∀ j, ∀ e : I → ℤ, ∑ i, e i = 0 → (∀ k, torusCharacter e (source k) = 1) →
      torusCharacter e (targets j) = 1)
    (access : DomainProductQuery F.planarHomBasis M U w Ds B T qbits wbits oracle) :
    ∃ (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
      (results : Fin m → Matrix (Fin q) (Fin q) E.K),
      (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
      (∀ j i, E.intoQbar (results j (left i) (right i)) = (targets j i : Qbar)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis
        (appendFamily (fun k x y => embed (M k x y)) results)
        (fun k x => embed (U k x)) (fun x => embed (w x)) Ds
        (appendFamily B (fun _ : Fin m => allowed)) T qbits wbits oracle) := by
  induction m with
  | zero =>
    refine ⟨F, AlgHom.id ℚ F.K, Fin.elim0, fun _ => rfl, fun j => j.elim0, ⟨?_⟩⟩
    exact domainProductQueryCongr F.planarHomBasis U w Ds T (appendFamily_zero _ _).symm
      (appendFamily_zero _ _).symm access
  | succ m ih =>
    obtain ⟨E₁, embed₁, results₁, read₁, values₁, ⟨paid₁⟩⟩ :=
      ih (fun j => targets j.castSucc) (fun j => relations j.castSucc)
    let M₁ : Fin (b+m) → Matrix (Fin q) (Fin q) E₁.K :=
      appendFamily (fun k x y => embed₁ (M k x y)) results₁
    have oldB (k : Fin b) : appendFamily B (fun _ : Fin m => allowed) (Fin.castAdd m k) = B k :=
      appendFamily_old _ _ k
    have oldM (k : Fin b) (x y : Fin q) : M₁ (Fin.castAdd m k) x y = embed₁ (M k x y) :=
      appendFamily_old_apply _ _ k x y
    have places₁ (k : Fin a) (x y : Fin dt) (h : allowed x y) :
        appendFamily B (fun _ : Fin m => allowed) (Fin.castAdd m (old k)) x y :=
      (oldB (old k)).symm ▸ places k x y h
    have unitPlaces₁ (x y : Fin dt) (h : allowed x y) :
        appendFamily B (fun _ : Fin m => allowed) (Fin.castAdd m unit) x y :=
      (oldB unit).symm ▸ unitPlaces x y h
    have unitLive₁ (i : I) : M₁ (Fin.castAdd m unit) (left i) (right i) ≠ 0 := by
      rw [oldM]
      exact (map_ne_zero embed₁).mpr (unitLive i)
    have sourceRead₁ (k : Fin a) (i : I) :
        (source k i : Qbar) = E₁.intoQbar (M₁ (Fin.castAdd m (old k)) (left i) (right i)) := by
      rw [oldM, read₁]
      exact source_read k i
    obtain ⟨E₂, embed₂, result, read₂, value₂, ⟨paid₂⟩⟩ :=
      exists_fixedFieldScaledTorusPointQuery E₁ M₁ (fun k x => embed₁ (U k x))
        (fun x => embed₁ (w x)) Ds (appendFamily B (fun _ : Fin m => allowed)) T
        (fun k => Fin.castAdd m (old k)) (Fin.castAdd m unit) allowed places₁ unitPlaces₁
        left right unitLive₁ source (targets (Fin.last m)) sourceRead₁
        (relations (Fin.last m)) paid₁
    let prev : Fin m → Matrix (Fin q) (Fin q) E₂.K := fun j => (results₁ j).map embed₂
    let results : Fin (m+1) → Matrix (Fin q) (Fin q) E₂.K :=
      Fin.snoc (α := fun _ => Matrix (Fin q) (Fin q) E₂.K) prev result
    have last : results (Fin.last m) = result :=
      Fin.snoc_last (α := fun _ => Matrix (Fin q) (Fin q) E₂.K) _ _
    have earlier (j : Fin m) : results j.castSucc = prev j :=
      Fin.snoc_castSucc (α := fun _ => Matrix (Fin q) (Fin q) E₂.K) _ _ _
    have family : (fun k x y => embed₂ (M₁ k x y)) =
        appendFamily (fun k x y => (embed₂.comp embed₁) (M k x y))
          (fun j : Fin m => results j.castSucc) := by
      funext k x y
      refine Fin.addCases (fun k' => ?_) (fun j => ?_) k
      · exact (congrArg embed₂ (oldM k' x y)).trans (appendFamily_old_apply
          (fun k x y => (embed₂.comp embed₁) (M k x y)) (fun j => results j.castSucc) k' x y).symm
      · refine (congrArg embed₂ (appendFamily_new_apply _ results₁ j x y)).trans ?_
        refine Eq.trans ?_ (appendFamily_new_apply
          (fun k x y => (embed₂.comp embed₁) (M k x y)) (fun j => results j.castSucc) j x y).symm
        exact (congrFun (congrFun (earlier j) x) y).symm
    rw [family] at paid₂
    refine ⟨E₂, embed₂.comp embed₁, results, fun x => (read₂ _).trans (read₁ x),
      fun j i => ?_, ⟨?_⟩⟩
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · exact (congrArg E₂.intoQbar (congrFun (congrFun last (left i)) (right i))).trans
          (value₂ i)
      · exact (congrArg E₂.intoQbar (congrFun (congrFun (earlier j') (left i)) (right i))).trans
          ((read₂ _).trans (values₁ j' i))
    · refine domainProductQueryCongr E₂.planarHomBasis _ _ Ds T ?_
        (appendFamily_succ _ _).symm paid₂
      exact ((appendFamily_succ (fun k x y => (embed₂.comp embed₁) (M k x y)) results).trans
        (congrArg (appendOne (appendFamily (fun k x y => (embed₂.comp embed₁) (M k x y))
          (fun j => results j.castSucc))) last)).symm

end General

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- **Lemma 21.2, third assertion: every finite list of algebraic points of
the Ising torus is insertable.** For an ordered pair of shores `(s,t)` and
points `targets j` of the Ising torus over the algebraic numbers, there are
finitely many binary gadgets `roster` from shore `s` to shore `t`, an exact
finite extension `E` of the field of the block, and tables `results j` over
`E` that read as `targets j` from shore `s` to shore `t`, such that the typed
language consisting of the original edge, the values of the gadgets of the
roster and the tables `results j`, each of the latter two placed from shore
`s` to shore `t`, has a costed reduction to the problem of the block. -/
theorem exists_isingTorusListQuery (s t : Fin 2) {m : ℕ}
    (targets : Fin m → Dom s × Dom t → Qbarˣ) (mem : ∀ j, targets j ∈ isingTorus D s t Qbar) :
    ∃ (a : ℕ) (roster : Fin a → ActualBipartiteBinary s t)
      (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
      (results : Fin m → Matrix (Fin (l+r)) (Fin (l+r)) E.K),
      (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
      (∀ j (x : Dom s) (y : Dom t), E.intoQbar (results j x.val y.val) = (targets j (x,y) : Qbar)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis
        (appendFamily
          (appendFamily (fun _ : Fin 1 => Matrix.of (fun x y => embed (D.nativeTable x y)))
            (fun k => Matrix.of (fun x y => embed (D.actualBinaryValue (roster k) x y))))
          results)
        (fun i : Fin 0 => i.elim0) (fun _ => 1) (crossDomains l r)
        (appendFamily (appendFamily sidePolicies (fun (_ : Fin a) x y => x = s ∧ y = t))
          (fun (_ : Fin m) x y => x = s ∧ y = t)) emptyPolicies
        SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding
        (value D.originalPresentation.symmetricBlockPresentation)) := by
  obtain ⟨a, roster, tests⟩ := D.exists_finiteActualCrossRoster s t
  let family : Fin (a+1) → ActualBipartiteBinary s t :=
    Fin.cons (isolatedCrossScalar s t s) (fun k => (roster k).val)
  let tables := appendFamily (fun _ : Fin 1 => Matrix.of D.nativeTable)
    (fun k => D.actualBinaryValue (family k))
  let policies := appendFamily sidePolicies
    (fun (_ : Fin (a+1)) (x y : Fin 2) => x = s ∧ y = t)
  let old (k : Fin a) : Fin (1+(a+1)) := Fin.natAdd 1 k.succ
  let unit : Fin (1+(a+1)) := Fin.natAdd 1 0
  have places (k : Fin a) (x y : Fin 2) (h : x = s ∧ y = t) : policies (old k) x y := by
    simpa only [policies, old, appendFamily_new] using h
  have unitPlaces (x y : Fin 2) (h : x = s ∧ y = t) : policies unit x y := by
    simpa only [policies, unit, appendFamily_new] using h
  let _ : NumberField F.K := F.numberField
  have unitLive (p : Dom s × Dom t) : tables unit p.1.val p.2.val ≠ 0 := by
    rw [show tables unit = D.actualBinaryValue (isolatedCrossScalar s t s) from
      appendFamily_new _ _ _, D.actualBinaryValue_isolatedCrossScalar]
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨p.1⟩).ne'
  have source_read (k : Fin a) (p : Dom s × Dom t) :
      (D.actualCrossUnitTable (roster k) p : Qbar) =
        F.intoQbar (tables (old k) p.1.val p.2.val) := by
    rw [show tables (old k) = D.actualBinaryValue (roster k).val from appendFamily_new _ _ _]
    rfl
  have relations (j : Fin m) (e : Dom s × Dom t → ℤ) (sum : ∑ i, e i = 0)
      (equal : ∀ k, torusCharacter e (D.actualCrossUnitTable (roster k)) = 1) :
      torusCharacter e (targets j) = 1 := by
    refine mem j e ⟨sum, (tests e).mp fun k => ?_⟩
    rw [equal]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow _⟩
  obtain ⟨E, embed, results, fieldRead, values, ⟨paid⟩⟩ :=
    exists_fixedFieldScaledTorusListQuery m F tables (fun i : Fin 0 => i.elim0) (fun _ => 1)
      (crossDomains l r) policies emptyPolicies old unit (fun x y => x = s ∧ y = t) places
      unitPlaces (fun p : Dom s × Dom t => p.1.val) (fun p => p.2.val) unitLive
      (fun k => D.actualCrossUnitTable (roster k)) targets source_read relations
      (D.actualBinaryFamilyPublicQuery family)
  have matrix :
      (fun k x y => embed (tables k x y)) =
        appendFamily (fun _ : Fin 1 => Matrix.of (fun x y => embed (D.nativeTable x y)))
          (fun k => Matrix.of (fun x y => embed (D.actualBinaryValue (family k) x y))) := by
    funext k x y
    refine Fin.addCases ?_ ?_ k
    · intro j
      simp only [tables, appendFamily_old, Matrix.of_apply]
    · intro j
      simp only [tables, appendFamily_new, Matrix.of_apply]
  have empty : (fun (i : Fin 0) (x : Fin (l+r)) => embed ((i.elim0 : Fin (l+r) → F.K) x)) =
      (fun (i : Fin 0) => (i.elim0 : Fin (l+r) → E.K)) := by
    funext i
    exact Fin.elim0 i
  have weight : (fun _ : Fin (l+r) => embed (1 : F.K)) = fun _ => (1 : E.K) :=
    funext fun _ => map_one embed
  rw [matrix, empty, weight] at paid
  exact ⟨a+1, family, E, embed, results, fieldRead, fun j x y => values j (x,y), ⟨paid⟩⟩

end SymPlGH.Paper
