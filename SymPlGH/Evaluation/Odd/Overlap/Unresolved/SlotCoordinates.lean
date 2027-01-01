module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotLaw

/-!
# The coordinates of the labelled slots (Theorem 15.22)

Theorem 15.22.

From the slot data of the transport (`SlotData`) and the coordinates (`CoordinateStatement`),
complex terminal data (`ComplexTerminal`). The non-paired slot types form a sub-alphabet (indexed
by `Fintype.equivFin`) with the projective group bases of the slot data; the coordinates give on it
a unitary change of basis `B` to homogeneous vectors of parities `par'`, coordinates with affine
parity, and coset support with quadratic phase for every spinor with the modulus property. The new
slot alphabet keeps the spin spaces, the paired types with their parities and the non-paired types
with the parities `par'`; the identification and the spinors are read in the new bases (the
identity on the paired types). The law follows from the old law since the new bases are
homogeneous (`SlotChange.law_change`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace SlotChange

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open Structure
open scoped BigOperators ComplexOrder

/-! ## Matrices read with natural-number indices -/

/-- A nonzero entry of the natural-number reading of `X` is a nonzero entry of `X` in range. -/
theorem natMat_ne_zero {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) {a b : ℕ} (h : natMat X a b ≠ 0) :
    ∃ (ha : a < m) (hb : b < m), X ⟨a, ha⟩ ⟨b, hb⟩ ≠ 0 := by
  unfold natMat at h
  split_ifs at h with hh
  · exact ⟨hh.1, hh.2, h⟩
  · exact absurd rfl h

/-- The rows of the natural-number reading of a unitary are orthonormal. -/
theorem natMat_rows {m k : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (hX : Xᴴ * X = 1) (hk : m = k)
    (a a' : Fin k) :
    ∑ b : Fin k, natMat X a.val b.val * star (natMat X a'.val b.val) = if a = a' then 1 else 0 := by
  subst hk
  have h := congrArg (fun N => N a a') (mul_eq_one_comm.mp hX)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  simpa [ShiftClock.natMat_apply] using h

/-- The natural-number reading of an algebraic matrix has algebraic entries. -/
theorem natMat_alg {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (hX : ∀ a b, IsAlgebraic ℚ (X a b))
    (a b : ℕ) : IsAlgebraic ℚ (natMat X a b) := by
  unfold natMat
  split_ifs
  · exact hX _ _
  · exact isAlgebraic_zero

/-! ## The sub-alphabet of the non-paired types -/

section Sub

variable {S' : SiteAlphabet} {paired : Fin S'.types → Bool} {n : ℕ}
  (e : {f : Fin S'.types // paired f = false} ≃ Fin n)

/-- The non-paired type of an index. -/
def phiOf (i : Fin n) : Fin S'.types := (e.symm i).val

/-- The index of a non-paired type. -/
def psiOf (f : Fin S'.types) (h : paired f = false) : Fin n := e ⟨f, h⟩

/-- The images of `φ` are unpaired types. -/
theorem phiOf_paired (i : Fin n) : paired (phiOf e i) = false := (e.symm i).2

/-- `φ` undoes `ψ` on unpaired types. -/
theorem phi_psi (f : Fin S'.types) (h : paired f = false) : phiOf e (psiOf e f h) = f := by
  simp [phiOf, psiOf]

/-- `ψ` undoes `φ`. -/
theorem psi_phi (i : Fin n) (h : paired (phiOf e i) = false) : psiOf e (phiOf e i) h = i := by
  simp [phiOf, psiOf]

/-- Applying `ψ` then `φ` to a list of unpaired types recovers it. -/
theorem map_pmap_psi : ∀ (l : List (Fin S'.types)) (H : ∀ f ∈ l, paired f = false),
    (l.pmap (psiOf e) H).map (phiOf e) = l
  | [], _ => rfl
  | f :: l, H => by
    simp only [List.pmap, List.map_cons, phi_psi]
    rw [map_pmap_psi l]

variable (BR : (i : Fin n) → SiteMat (subAlphabet S' (phiOf e)) i) (parR : Fin n → ℕ → ZMod 2)

/-- The change of basis of the slot types: `B` on the non-paired types, the identity on the
paired ones. -/
def bbOf (f : Fin S'.types) : ℕ → ℕ → ℂ :=
  if h : paired f = false then natMat (BR (psiOf e f h))
  else natMat (1 : Matrix (Fin (S'.spin f)) (Fin (S'.spin f)) ℂ)

/-- The new parities: `par'` on the non-paired types, the old ones on the paired types. -/
def parOf (f : Fin S'.types) : ℕ → ZMod 2 :=
  if h : paired f = false then parR (psiOf e f h) else S'.parity f

/-- At an unpaired type the basis coefficients are those of the given basis. -/
theorem bbOf_pos (f : Fin S'.types) (h : paired f = false) :
    bbOf e BR f = natMat (BR (psiOf e f h)) := dite_eq_left_of_eq_true (eq_true h)

/-- At a paired type the basis coefficients are those of the identity. -/
theorem bbOf_neg (f : Fin S'.types) (h : ¬ paired f = false) :
    bbOf e BR f = natMat (1 : Matrix (Fin (S'.spin f)) (Fin (S'.spin f)) ℂ) :=
  dite_eq_right_of_eq_false (eq_false h)

/-- At an unpaired type the parity is the given parity. -/
theorem parOf_pos (f : Fin S'.types) (h : paired f = false) :
    parOf e parR f = parR (psiOf e f h) := dite_eq_left_of_eq_true (eq_true h)

/-- At a paired type the parity is the original parity. -/
theorem parOf_neg (f : Fin S'.types) (h : ¬ paired f = false) :
    parOf e parR f = S'.parity f := dite_eq_right_of_eq_false (eq_false h)

/-- `ψ` preserves spins. -/
theorem spin_psi (f : Fin S'.types) (h : paired f = false) :
    S'.spin (phiOf e (psiOf e f h)) = S'.spin f := by rw [phi_psi]

/-- The basis coefficients at `φ i` are those of `BR i`. -/
theorem bbOf_phi (i : Fin n) (a b : Fin (S'.spin (phiOf e i))) :
    bbOf e BR (phiOf e i) a.val b.val = BR i a b := by
  rw [bbOf_pos e BR _ (phiOf_paired e i)]
  have key : ∀ j (hj : j = i), natMat (BR j) a.val b.val = BR i a b := by
    intro j hj; subst hj; exact ShiftClock.natMat_apply _ _ _
  exact key _ (psi_phi e i _)

/-- A nonzero basis coefficient has second index below the spin. -/
theorem bbOf_lt (f : Fin S'.types) (a b : ℕ) (h : bbOf e BR f a b ≠ 0) : b < S'.spin f := by
  by_cases hf : paired f = false
  · rw [bbOf_pos e BR f hf] at h
    obtain ⟨-, hb, -⟩ := natMat_ne_zero _ h
    have := spin_psi e f hf
    change b < S'.spin (phiOf e (psiOf e f hf)) at hb
    omega
  · rw [bbOf_neg e BR f hf] at h
    exact (natMat_ne_zero _ h).2.1

/-- The basis coefficients join indices of matching parity. -/
theorem bbOf_par (hBpar : ∀ i (a b : Fin (S'.spin (phiOf e i))), BR i a b ≠ 0 →
      S'.parity (phiOf e i) a.val = parR i b.val)
    (f : Fin S'.types) (a b : ℕ) (h : bbOf e BR f a b ≠ 0) :
    S'.parity f a = parOf e parR f b := by
  by_cases hf : paired f = false
  · rw [bbOf_pos e BR f hf] at h
    rw [parOf_pos e parR f hf]
    obtain ⟨ha, hb, hne⟩ := natMat_ne_zero _ h
    have := hBpar _ _ _ hne
    have hs : S'.parity (phiOf e (psiOf e f hf)) = S'.parity f := by rw [phi_psi]
    exact (congrFun hs a).symm.trans this
  · rw [bbOf_neg e BR f hf] at h
    rw [parOf_neg e parR f hf]
    obtain ⟨ha, hb, hne⟩ := natMat_ne_zero _ h
    have : a = b := by
      by_contra hab
      exact hne (one_apply_ne (fun h' => hab (congrArg Fin.val h')))
    rw [this]

/-- The basis coefficients have orthonormal rows. -/
theorem bbOf_rows (hBu : ∀ i, (BR i)ᴴ * BR i = 1) : RowUnitary (bbOf e BR) := by
  intro f a a'
  by_cases hf : paired f = false
  · rw [bbOf_pos e BR f hf]
    exact natMat_rows _ (hBu _) (spin_psi e f hf) a a'
  · rw [bbOf_neg e BR f hf]
    exact natMat_rows _ (by simp) rfl a a'

/-- The basis coefficients are algebraic. -/
theorem bbOf_alg (hBalg : ∀ i a b, IsAlgebraic ℚ (BR i a b)) (f : Fin S'.types) (a b : ℕ) :
    IsAlgebraic ℚ (bbOf e BR f a b) := by
  by_cases hf : paired f = false
  · rw [bbOf_pos e BR f hf]
    exact natMat_alg _ (hBalg _) a b
  · rw [bbOf_neg e BR f hf]
    refine natMat_alg _ (fun a b => ?_) a b
    rw [Matrix.one_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

variable {M : ℕ} (rankR : Fin n → ℕ) (coordR : (i : Fin n) → ℕ → (Fin (rankR i) → ZMod M))

/-- The ranks of the coordinates of the slot types (zero on the paired types). -/
def rank2 (f : Fin S'.types) : ℕ := if h : paired f = false then rankR (psiOf e f h) else 0

/-- At an unpaired type the rank is the given rank. -/
theorem rank2_eq (f : Fin S'.types) (h : paired f = false) :
    rank2 e rankR f = rankR (psiOf e f h) := dite_eq_left_of_eq_true (eq_true h)

/-- The coordinates of the slot types (zero on the paired types). -/
def coord2 (f : Fin S'.types) (a : ℕ) : Fin (rank2 e rankR f) → ZMod M :=
  if h : paired f = false then fun i => coordR (psiOf e f h) a (Fin.cast (rank2_eq e rankR f h) i)
  else 0

/-- At an unpaired type the coordinates are the given coordinates. -/
theorem coord2_eq (f : Fin S'.types) (h : paired f = false) (a : ℕ) :
    coord2 e rankR coordR f a =
      fun i => coordR (psiOf e f h) a (Fin.cast (rank2_eq e rankR f h) i) :=
  dite_eq_left_of_eq_true (eq_true h)

/-- The rank at `φ i` is `rankR i`. -/
theorem rank2_phi (i : Fin n) : rank2 e rankR (phiOf e i) = rankR i := by
  rw [rank2_eq e rankR _ (phiOf_paired e i), psi_phi]

/-- The coordinates at `φ i` are those of `coordR i`. -/
theorem coord2_phi (i : Fin n) (a : ℕ) (j : Fin (rank2 e rankR (phiOf e i))) :
    coord2 e rankR coordR (phiOf e i) a j = coordR i a (Fin.cast (rank2_phi e rankR i) j) := by
  rw [coord2_eq e rankR coordR _ (phiOf_paired e i)]
  have key : ∀ i' (hi : i' = i) (h1 : rank2 e rankR (phiOf e i) = rankR i'),
      coordR i' a (Fin.cast h1 j) = coordR i a (Fin.cast (rank2_phi e rankR i) j) := by
    intro i' hi h1; subst hi; rfl
  exact key _ (psi_phi e i _) _

end Sub

/-- Changing the parities of an alphabet does not change its valid lists. -/
theorem validLists_reparity {S' : SiteAlphabet} (P : Fin S'.types → ℕ → ZMod 2) :
    ∀ w : List (Fin S'.types),
      Factor.validLists (S := reparity S' P) w = Factor.validLists (S := S') w
  | [] => rfl
  | t :: w => by
    have h1 : Factor.validLists (S := reparity S' P) (t :: w) =
        (Finset.range (S'.spin t) ×ˢ Factor.validLists (S := reparity S' P) w).image
          fun p => p.1 :: p.2 := rfl
    have h2 : Factor.validLists (S := S') (t :: w) =
        (Finset.range (S'.spin t) ×ˢ Factor.validLists (S := S') w).image
          fun p => p.1 :: p.2 := rfl
    rw [h1, h2, validLists_reparity P w]

/-- The index lists of a reparitied alphabet are the valid lists of the original. -/
theorem indexLists_reparity {S' : SiteAlphabet} (P : Fin S'.types → ℕ → ZMod 2)
    (w : List (Fin S'.types)) : indexLists (reparity S' P) w = Factor.validLists (S := S') w :=
  validLists_reparity P w

/-- Changing the parities of an alphabet does not change concatenated coordinates. -/
theorem concatCoords_reparity {S' : SiteAlphabet} (P : Fin S'.types → ℕ → ZMod 2) {M : ℕ}
    (r : Fin S'.types → ℕ) (c : (f : Fin S'.types) → ℕ → (Fin (r f) → ZMod M)) :
    ∀ (w : List (Fin S'.types)) (ℓ : List ℕ),
      concatCoords (S' := reparity S' P) r c w ℓ = concatCoords (S' := S') r c w ℓ
  | [], ℓ => by cases ℓ <;> rfl
  | _ :: _, [] => rfl
  | f :: w, a :: as => by
    funext i
    simp only [concatCoords]
    rw [concatCoords_reparity P r c w as]

/-- Valid assignments have valid letters. -/
theorem validLetters_of_mem {S : SiteAlphabet} :
    ∀ {w : List (Fin S.types)} {ℓ : List ℕ}, ℓ ∈ Factor.validLists w → Doubling.ValidLetters w ℓ
  | [], ℓ, h => by
    simp [Factor.validLists, blockMarginal.validLists] at h
    subst h
    exact List.Forall₂.nil
  | t :: w, ℓ, h => by
    have hv : Factor.validLists (t :: w) =
        (Finset.range (S.spin t) ×ˢ Factor.validLists w).image fun p => p.1 :: p.2 := rfl
    rw [hv] at h
    obtain ⟨⟨c, y⟩, hcy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hc, hy⟩ := Finset.mem_product.mp hcy
    exact List.Forall₂.cons (Finset.mem_range.mp hc) (validLetters_of_mem hy)

/-- Valid letters form a valid assignment. -/
theorem mem_of_validLetters {S : SiteAlphabet} :
    ∀ {w : List (Fin S.types)} {ℓ : List ℕ}, Doubling.ValidLetters w ℓ → ℓ ∈ Factor.validLists w
  | [], [], _ => by simp [Factor.validLists, blockMarginal.validLists]
  | t :: w, c :: y, h => by
    cases h with
    | cons hc hy =>
      have hv : Factor.validLists (t :: w) =
          (Finset.range (S.spin t) ×ˢ Factor.validLists w).image fun p => p.1 :: p.2 := rfl
      rw [hv]
      exact Finset.mem_image.mpr ⟨(c, y), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hc, mem_of_validLetters hy⟩, rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

end SlotChange

namespace Structure

open Matrix SlotChange
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open scoped BigOperators ComplexOrder

/-- **(for Lemma 15.21), the coordinates of the labelled slots (C).** -/
theorem slotCoordinateStatement : SlotCoordinateStatement := by
  intro hco L S conj C F spinors Z D
  classical
  let e := Fintype.equivFin {f : Fin Z.S'.types // D.paired f = false}
  set n := Fintype.card {f : Fin Z.S'.types // D.paired f = false}
  have hφ : ∀ i, D.paired (phiOf e i) = false := phiOf_paired e
  obtain ⟨M, hM2, hM0, rankR, coordR, BR, parR, hBu, hBalg, hBpar, hinj, hsub, haff, hcoset⟩ :=
    hco (subAlphabet Z.S' (phiOf e)) (subG (fun f => D.paired f = false) D.G hφ)
  set bb := bbOf e BR with hbbdef
  set P := parOf e parR with hPdef
  have hb : ∀ f a b, bb f a b ≠ 0 → b < Z.S'.spin f := bbOf_lt e BR
  have hpar : ∀ f a b, bb f a b ≠ 0 → Z.S'.parity f a = P f b := bbOf_par e BR parR hBpar
  have hrow : RowUnitary bb := bbOf_rows e BR hBu
  have halg : ∀ f a b, IsAlgebraic ℚ (bb f a b) := bbOf_alg e BR hBalg
  have hbb : ∀ i (a b : Fin (Z.S'.spin (phiOf e i))), bb (phiOf e i) a.val b.val = BR i a b :=
    bbOf_phi e BR
  refine ⟨⟨reparity Z.S' P, changeRef P bb Z.refinement, changeSp P bb D.sp, ?_, ?_, ?_, ?_, ?_, ?_,
    D.blocks, D.scalar, D.scalar_alg, D.cover, ?_, ?_⟩⟩
  · -- isometry
    intro t a b
    rw [indexLists_reparity]
    simp only [starRingEnd_apply]
    have := refinement_isometry Z t a b
    simp only [starRingEnd_apply] at this
    exact (lbc_inner bb hrow (Z.refinement.factors t) (Z.refinement.iso t a)
      (Z.refinement.iso t b)).trans this
  · -- evenness
    intro t a y hy
    obtain ⟨zs, -, hk, hf⟩ := lbc_ne_zero bb hy
    rw [refinement_even Z t a zs hf]
    exact congrArg List.sum
      (kern_ne_zero_zip bb Z.S'.parity P hpar (Z.refinement.factors t) zs y hk)
  · -- algebraic identification
    intro t a y _
    exact lbc_alg bb halg _ (fun zs _ => refinement_iso_alg Z t a zs) y
  · -- identification off valid lists
    intro t a y hy
    exact lbc_eq_zero_of_not_mem bb hb _ (by rwa [indexLists_reparity] at hy)
  · -- algebraic coefficients
    intro k ℓ _
    exact lbc_alg bb halg _ (D.coeff_alg k) ℓ
  · -- coefficients off valid lists
    intro k ℓ hℓ
    exact lbc_eq_zero_of_not_mem bb hb _ (by rwa [indexLists_reparity] at hℓ)
  · -- the law
    intro k x
    exact law_change P bb L hpar Z.refinement (spinors.sites k)
      (fun ℓ => L.complexEmbedding (spinors.coeff k ℓ)) D.sp (D.blocks k) (D.cover k) (D.scalar k)
      (D.law k) x
  · -- the terminal form
    refine ⟨D.paired, M, hM2, hM0, rank2 e rankR, coord2 e rankR coordR, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf a b ha hb' hab
      have hcr : coordR (psiOf e f hf) a = coordR (psiOf e f hf) b := by
        funext i'
        have := congrFun hab (Fin.cast (rank2_eq e rankR f hf).symm i')
        simpa [coord2_eq e rankR coordR f hf] using this
      have hs := spin_psi e f hf
      exact hinj _ a b (by change a < Z.S'.spin (phiOf e (psiOf e f hf)); rw [hs]; exact ha)
        (by change b < Z.S'.spin (phiOf e (psiOf e f hf)); rw [hs]; exact hb') hcr
    · intro f hf
      obtain ⟨H, hH⟩ := hsub (psiOf e f hf)
      refine ⟨{ carrier := {v | (fun i' => v (Fin.cast (rank2_eq e rankR f hf).symm i')) ∈ H}
                add_mem' := fun ha hb => H.add_mem ha hb
                zero_mem' := H.zero_mem
                neg_mem' := fun ha => H.neg_mem ha }, fun v => ?_⟩
      change (fun i' => v (Fin.cast (rank2_eq e rankR f hf).symm i')) ∈ H ↔ _
      rw [hH]
      have hs := spin_psi e f hf
      constructor
      · rintro ⟨a, ha, hav⟩
        refine ⟨a, by change a < Z.S'.spin (phiOf e (psiOf e f hf)) at ha; rw [hs] at ha; exact ha, ?_⟩
        funext i
        rw [coord2_eq e rankR coordR f hf]
        exact (congrFun hav _).trans rfl
      · rintro ⟨a, ha, hav⟩
        refine ⟨a, by change a < Z.S'.spin (phiOf e (psiOf e f hf)); rw [hs]; exact ha, ?_⟩
        funext i'
        rw [← hav, coord2_eq e rankR coordR f hf]
        rfl
    · intro f hf
      obtain ⟨e0, c, he⟩ := haff (psiOf e f hf)
      refine ⟨fun i => e0 (Fin.cast (rank2_eq e rankR f hf) i), c, fun a ha => ?_⟩
      have hs := spin_psi e f hf
      change ((M / 2 : ℕ) : ZMod M) * ((parOf e parR f a).val : ZMod M) = _
      rw [parOf_pos e parR f hf,
        he a (by change a < Z.S'.spin (phiOf e (psiOf e f hf)); rw [hs]; exact ha)]
      congr 1
      refine (Fintype.sum_equiv (finCongr (rank2_eq e rankR f hf)) _ _ (fun i => ?_)).symm
      rw [coord2_eq e rankR coordR f hf]
      rfl
    · -- homogeneous
      intro k ℓ ℓ' hv hv' hn hn'
      obtain ⟨zs, hzs, hk, hf⟩ := lbc_ne_zero bb hn
      obtain ⟨zs', hzs', hk', hf'⟩ := lbc_ne_zero bb hn'
      have h1 := kern_ne_zero_zip bb Z.S'.parity P hpar _ zs ℓ hk
      have h2 := kern_ne_zero_zip bb Z.S'.parity P hpar _ zs' ℓ' hk'
      have := D.homogeneous k zs zs' (validLetters_of_mem hzs) (validLetters_of_mem hzs') hf hf'
      change (List.zipWith P (D.sp.sites k) ℓ).sum = (List.zipWith P (D.sp.sites k) ℓ').sum
      rw [← h1, ← h2]
      exact this
    · -- shape
      intro k
      rcases D.shape k with hz | hp | ⟨hlab, hmod⟩
      · left
        intro ℓ _
        change lbc bb (D.sp.sites k) (D.sp.coeff k) ℓ = 0
        rw [lbc_congr bb _ (g := fun _ => 0) (fun zs hzs => hz zs hzs)]
        exact lbc_zero bb _ _
      · exact Or.inr (Or.inl hp)
      · set w := D.sp.sites k with hwdef
        let wR : List (Fin n) := w.pmap (psiOf e) hlab
        have hw : wR.map (phiOf e) = w := map_pmap_psi e w hlab
        have hmodR := modulus_of_map (fun f => D.paired f = false) D.G hφ wR (D.sp.coeff k) w hw
          hlab hmod
        by_cases hv0 : (fun a : SpinIdx (subAlphabet Z.S' (phiOf e)) wR =>
            D.sp.coeff k (idxList a)) = 0
        · left
          intro ℓ _
          change lbc bb w (D.sp.coeff k) ℓ = 0
          rw [lbc_congr bb _ (g := fun _ => 0) (fun zs hzs => ?_)]
          · exact lbc_zero bb _ _
          · rw [← hw, validLists_map] at hzs
            obtain ⟨b, rfl⟩ := exists_idxList_of_mem hzs
            exact congrFun hv0 b
        · right; right
          refine ⟨hlab, ?_⟩
          obtain ⟨c, o, J, q, hc, hq, hform⟩ := hcoset wR _ hv0 hmodR
          have key : ∀ ℓ ∈ Factor.validLists w, lbc bb w (D.sp.coeff k) ℓ =
              if concatCoords (S' := reparity Z.S' P) (rank2 e rankR) (coord2 e rankR coordR) w ℓ ∈
                  (fun j => o + j) '' (J : Set _) then
                c * q (concatCoords (S' := reparity Z.S' P) (rank2 e rankR)
                  (coord2 e rankR coordR) w ℓ - o)
              else 0 := by
            rw [← hw, validLists_map]
            intro ℓ hℓ
            obtain ⟨b, rfl⟩ := exists_idxList_of_mem hℓ
            rw [← basisChange_eq_lbc bb BR hbb, hform b]
            have hcc : concatCoords (S' := reparity Z.S' P) (rank2 e rankR) (coord2 e rankR coordR)
                (wR.map (phiOf e)) (idxList b) =
                concatCoords (S' := subAlphabet Z.S' (phiOf e)) rankR coordR wR (idxList b) :=
              (concatCoords_reparity P _ _ _ _).trans (concatCoords_map (S' := Z.S') _ _ rankR coordR
                (rank2_phi e rankR) (coord2_phi e rankR coordR) wR _)
            refine Eq.trans ?_ (congrArg (fun z => if z ∈ (fun j => o + j) '' (J : Set _) then
              c * q (z - o) else 0) hcc).symm
            rfl
          -- a nonzero coordinate in the new bases
          have hne : ∃ ℓ ∈ Factor.validLists w, lbc bb w (D.sp.coeff k) ℓ ≠ 0 := by
            by_contra hall
            push Not at hall
            obtain ⟨b, hb0⟩ : ∃ b : SpinIdx (subAlphabet Z.S' (phiOf e)) wR,
                D.sp.coeff k (idxList b) ≠ 0 := by
              by_contra h'
              push Not at h'
              exact hv0 (funext h')
            have hi := lbc_inner bb hrow w (D.sp.coeff k) (D.sp.coeff k)
            rw [Finset.sum_eq_zero (fun ys hys => by rw [hall ys hys, star_zero, zero_mul])] at hi
            have hmem : idxList b ∈ Factor.validLists w := by
              rw [← hw, validLists_map]; exact idxList_mem b
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg
              (fun zs _ => star_mul_self_nonneg (D.sp.coeff k zs))).mp hi.symm _ hmem
            rcases mul_eq_zero.mp h0 with h0 | h0
            · exact hb0 (star_eq_zero.mp h0)
            · exact hb0 h0
          obtain ⟨ℓ0, hℓ0, hne0⟩ := hne
          have hval := key ℓ0 hℓ0
          have halgv := lbc_alg bb halg w (D.coeff_alg k) ℓ0
          rw [hval] at hne0 halgv
          split_ifs at hne0 halgv with hmem
          swap
          · exact absurd rfl hne0
          obtain ⟨j, hjJ, hj⟩ := hmem
          set z := concatCoords (S' := reparity Z.S' P) (rank2 e rankR) (coord2 e rankR coordR) w ℓ0
          have hjz : z - o = j := by rw [← hj, add_sub_cancel_left]
          have hqj : q (z - o) ^ M = 1 := by
            have := hq.pow ⟨j, hjJ⟩
            rw [hjz]; exact this
          have hq0 : q (z - o) ≠ 0 := by
            intro h0; rw [h0, zero_pow hM0.ne'] at hqj; exact zero_ne_one hqj
          have hqinv : IsAlgebraic ℚ (q (z - o))⁻¹ := by
            have : IsIntegral ℚ ((q (z - o))⁻¹ ^ M) := by
              rw [inv_pow, hqj, inv_one]; exact isIntegral_one
            exact (IsIntegral.of_pow hM0 this).isAlgebraic
          have hcalg : IsAlgebraic ℚ c := by
            have : c = c * q (z - o) * (q (z - o))⁻¹ := by field_simp
            rw [this]
            exact halgv.mul hqinv
          exact ⟨c, o, J, q, hc, hcalg, hq, fun ℓ hℓ => key ℓ (by rwa [indexLists_reparity] at hℓ)⟩

end Structure

end SymPlGH.Evaluation.Odd.Overlap
