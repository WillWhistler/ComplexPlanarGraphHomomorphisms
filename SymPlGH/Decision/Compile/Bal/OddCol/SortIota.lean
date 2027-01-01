module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColIds
public import SymPlGH.Decision.ReplicaDatum.OrdinaryMixed
public import SymPlGH.Decision.Diagram.LitFlat

/-!
# The encodings of the sorts of the odd branch (Section 15)

Section 44 (the two carrier letters are `V = V_{L,1}` and `V^∨ = V_{L,-1}`, and each original letter is
encoded in `V^k`: `ι_{L,u} e_x = e_x^{⊗k}` on the left shore and `ι_{R,u} e_y = (U e_y)^{⊗k}` on the right
shore, with `U = H/√q`), Theorem 43.4 (each letter represented by an isometry `ι` into a word of carriers).

At a cyclic datum `cc` with `n` colours, on the `q = n^4` colours of the replica:

* `cexpTable`: the edge table `ζ^{cExp}` on `n` colours, `ζ = exp(2πi/2^t)`;
* `edgeRep`: **the replicated edge** `H_λ` at a left and a right colour, `∏_p (ζ^{cExp(y_p, z_p)})^{λ_p}`;
* `rightU`: the right-shore unitary `U = H/√q`, `√q = n²`;
* `copyEnc`: the flat matrix of `e_x ↦ (U e_x)^{⊗k}` for a coordinate map `U`; `sortIota`: **the encodings of the
  sorts**, the copies `e_x ↦ e_x^{⊗k}` on the left shore and `e_y ↦ (U e_y)^{⊗k}` on the right shore, `k` the power of
  the sort (`sortK`);
* `sortIota_boxed`, `sortIota_iso`: the encodings have the sizes of the carrier words of the sorts, and are isometries,
  `ι^* ι = 1`, when the edge table is complex Hadamard (`rightU_orth`: the columns of `U` are orthonormal, by the
  twists of a Hadamard table with entries in `μ_{2^t}`, `hadamard_entrywise_pow`).

At the cyclic datum of a certificate and an outcome of (Theorem 11.1) described by it:

* `cycOf_eq`: the index, the number of colours and the edge exponents of the datum are those of the certificate;
* `litQ_eq_of_cert`: **the literal size is the order `n^4` of the replica of the outcome**;
* `cexpTable_hadamard`: **the edge table is complex Hadamard**, the table `C` of the outcome read at `ζ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open Matrix SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Branch
  SymPlGH.Decision.Diagram
open SymPlGH.Decision.Arithmetic (sortedWeight)

variable (cc : CycCode) [NeZero cc.2.2.1]

/-! ### The replicated edge -/

/-- **The edge table** `ζ^{cExp}` of the cyclic datum on its `n` colours, `ζ = exp(2πi/2^t)`. -/
def cexpTable : Matrix (Fin cc.2.2.1) (Fin cc.2.2.1) ℂ :=
  Matrix.of fun x y => zetaTwo cc.1 ^ ((cc.2.2.2.1.getD x []).getD y 0)

/-- **The replicated edge** `H_λ` at a left colour `y` and a right colour `z` of the replica: the product over the
positions of the replica of the edge table at the digits, each raised to its digit exponent. -/
def edgeRep (y z : litC cc) : ℂ := ∏ p : Fin (repDeg cc), cexpTable cc (y p) (z p) ^ sortedWeight p

/-- The edge entry of two colourings is the product over the replica coordinates of the weighted
    exponent table entries. -/
theorem edgeRep_eq_prod (y z : litC cc) :
    edgeRep cc y z = ∏ p : Fin (repDeg cc), cexpTable cc (y p) (z p) ^ sortedWeight p :=
  rfl

/-- **The right-shore unitary** `U = H/√q`, `√q = n²` (Section 44). -/
def rightU (y z : litC cc) : ℂ := ((cc.2.2.1 : ℂ) ^ 2)⁻¹ * edgeRep cc y z

/-! ### The encodings of the sorts -/

/-- The flat matrix of `e_x ↦ (U e_x)^{⊗k}` on the literal coordinates, for a coordinate map `U`. -/
def copyEnc (U : litC cc → litC cc → ℂ) (k : ℕ) : FM :=
  flat (C := litC cc) k 1 fun ys xs => (ys.map fun y => U y (xs.headD 0)).prod

/-- **The encodings of the sorts** (for Lemma 15.6): `ι_{L,u} e_x = e_x^{⊗k}` on the left shore and `ι_{R,u} e_y =
(U e_y)^{⊗k}` on the right shore, `k` the power of the sort. -/
def sortIota (x : OddSort (2 ^ (cc.1 + 1))) : FM :=
  copyEnc cc (if x.1 then rightU cc else fun y z => if y = z then 1 else 0) (sortK cc x)

/-- The number of reference letters of every sort index is nonzero. -/
theorem sortKi_ne_zero {h i : ℕ} (hh : 0 < h) (hi : i < 2 * h) : sortKi h i ≠ 0 := by
  unfold sortKi
  split_ifs <;> omega

/-- The power of a sort is positive. -/
theorem sortK_ne_zero (x : OddSort (2 ^ (cc.1 + 1))) : sortK cc x ≠ 0 := by
  obtain ⟨s, u⟩ := x
  have : NeZero (2 ^ (cc.1 + 1)) := ⟨(pow_pos two_pos _).ne'⟩
  have hu : u.val < 2 ^ (cc.1 + 1) := ZMod.val_lt u
  refine sortKi_ne_zero (pow_pos two_pos _) ?_
  unfold sortIdx
  cases s <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- The copy encoding of `k` coordinates is boxed to size `q^k × q`. -/
theorem copyEnc_boxed (U : litC cc → litC cc → ℂ) (k : ℕ) : Boxed (litQ cc ^ k) (litQ cc) (copyEnc cc U k) := by
  have h := boxed_flat (C := litC cc) k 1 fun ys xs => (ys.map fun y => U y (xs.headD 0)).prod
  rw [card_litC, pow_one] at h
  exact h

/-- **The encodings of the sorts have the sizes of the carrier words of the sorts.** -/
theorem sortIota_boxed (x : OddSort (2 ^ (cc.1 + 1))) :
    Boxed (litQ cc ^ sortK cc x) (litQ cc) (sortIota cc x) :=
  copyEnc_boxed cc _ _

/-- The sum over the colour lists of length `k` of a product of one function along the list. -/
theorem lsum_prod_map (g : litC cc → ℂ) :
    ∀ k : ℕ, lsum (C := litC cc) k (fun zs => (zs.map g).prod) = (∑ c, g c) ^ k
  | 0 => by rw [lsum_zero, pow_zero]; rfl
  | k + 1 => by
    rw [lsum_succ, pow_succ', Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← lsum_prod_map g k]
    simp only [lsum, List.map_cons, List.prod_cons, Finset.mul_sum]

/-- **The encoding of a coordinate map with orthonormal columns is an isometry**: `ι^* ι = 1` on `q` coordinates. -/
theorem copyEnc_iso (U : litC cc → litC cc → ℂ)
    (hU : ∀ z z', ∑ y, star (U y z) * U y z' = if z = z' then 1 else 0) {k : ℕ} (hk : k ≠ 0) :
    fmul (litQ cc) (litQ cc ^ k) (litQ cc) (fadj (litQ cc ^ k) (litQ cc) (copyEnc cc U k)) (copyEnc cc U k) =
      fid (litQ cc) := by
  have e1 := fadj_flat (C := litC cc) k 1 fun ys xs => (ys.map fun y => U y (xs.headD 0)).prod
  have e2 := fmul_flat (C := litC cc) 1 k 1 (fun ys xs => star ((xs.map fun y => U y (ys.headD 0)).prod))
    fun ys xs => (ys.map fun y => U y (xs.headD 0)).prod
  have e3 := fid_flat (C := litC cc) 1
  rw [card_litC, pow_one] at e1 e2 e3
  refine (congrArg (fmul (litQ cc) (litQ cc ^ k) (litQ cc) · (copyEnc cc U k)) e1).trans (e2.trans
    (Eq.trans ?_ e3.symm))
  refine flat_congr fun ys xs hys hxs => ?_
  obtain ⟨a, rfl⟩ : ∃ a, ys = [a] := List.length_eq_one_iff.mp hys
  obtain ⟨b, rfl⟩ : ∃ b, xs = [b] := List.length_eq_one_iff.mp hxs
  have e : ∀ zs : List (litC cc), star ((zs.map fun y => U y a).prod) * (zs.map fun y => U y b).prod =
      (zs.map fun y => star (U y a) * U y b).prod := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons, List.prod_cons, star_mul', ← ih]
      ring
  simp only [List.headD_cons, e, lsum_prod_map, hU, List.singleton_inj]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, zero_pow hk]

/-! ### The orthogonality of the replicated edge -/

variable {cc}

/-- **The columns of the replicated edge are orthogonal of norm `q`** when the edge table is complex Hadamard: each
digit is a twist of the table at a digit exponent prime to `2^t`, Hadamard by `hadamard_entrywise_pow`. -/
theorem edgeRep_orth (hT : cexpTable cc * (cexpTable cc)ᴴ = (cc.2.2.1 : ℂ) • (1 : Matrix _ _ ℂ)) (z z' : litC cc) :
    ∑ y, star (edgeRep cc y z) * edgeRep cc y z' = if z = z' then (litQ cc : ℂ) else 0 := by
  have hroot : ∀ x y, cexpTable cc x y ^ (2 ^ cc.1) = 1 := fun x y => by
    rw [cexpTable, Matrix.of_apply, ← pow_mul, mul_comm, pow_mul, zetaTwo_pow, one_pow]
  have hcol : ∀ p : Fin (repDeg cc), ∀ c c' : Fin cc.2.2.1,
      ∑ a, star (cexpTable cc a c ^ sortedWeight p) * cexpTable cc a c' ^ sortedWeight p =
        if c = c' then (cc.2.2.1 : ℂ) else 0 := by
    intro p c c'
    have hodd : (sortedWeight p).Coprime (2 ^ cc.1) := by
      refine Nat.Coprime.pow_right _ ?_
      unfold sortedWeight
      split_ifs <;> decide
    have hH := SymPlGH.Decision.ReplicaDatum.hadamard_entrywise_pow (pow_pos two_pos cc.1) hodd hroot hT
    set H := (cexpTable cc).map (· ^ sortedWeight p) with hHdef
    have hn : (cc.2.2.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have h1 : ((cc.2.2.1 : ℂ)⁻¹ • H) * Hᴴ = 1 := by rw [smul_mul_assoc, hH, smul_smul, inv_mul_cancel₀ hn, one_smul]
    have h2 : Hᴴ * H = (cc.2.2.1 : ℂ) • 1 := by
      have h3 := mul_eq_one_comm.mp h1
      rw [mul_smul_comm] at h3
      calc Hᴴ * H = (cc.2.2.1 : ℂ) • ((cc.2.2.1 : ℂ)⁻¹ • (Hᴴ * H)) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
        _ = (cc.2.2.1 : ℂ) • 1 := by rw [h3]
    have h4 := congrFun (congrFun h2 c) c'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h4
    simpa only [hHdef, Matrix.conjTranspose_apply, Matrix.map_apply] using h4
  have e : ∑ y : litC cc, ∏ p : Fin (repDeg cc),
      star (cexpTable cc (y p) (z p) ^ sortedWeight p) * cexpTable cc (y p) (z' p) ^ sortedWeight p =
        ∏ p : Fin (repDeg cc), ∑ a,
          star (cexpTable cc a (z p) ^ sortedWeight p) * cexpTable cc a (z' p) ^ sortedWeight p := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [edgeRep_eq_prod, star_prod, ← Finset.prod_mul_distrib]
  rw [e]
  simp only [hcol]
  by_cases hzz : z = z'
  · subst hzz
    have h1 : ∀ p : Fin (repDeg cc), (if z p = z p then (cc.2.2.1 : ℂ) else 0) = cc.2.2.1 := fun p => ite_eq_left rfl
    rw [Finset.prod_congr rfl fun p _ => h1 p, Finset.prod_const, Finset.card_fin, ite_eq_left rfl]
    simp only [litQ, repDeg, Nat.cast_pow]
  · obtain ⟨p, hp⟩ : ∃ p, z p ≠ z' p := by
      by_contra h
      exact hzz (funext fun p => not_not.mp fun hp => h ⟨p, hp⟩)
    rw [ite_eq_right hzz]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)

/-- **The columns of the right-shore unitary are orthonormal** when the edge table is complex Hadamard. -/
theorem rightU_orth (hT : cexpTable cc * (cexpTable cc)ᴴ = (cc.2.2.1 : ℂ) • (1 : Matrix _ _ ℂ)) (z z' : litC cc) :
    ∑ y, star (rightU cc y z) * rightU cc y z' = if z = z' then 1 else 0 := by
  have hn : ((cc.2.2.1 : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne _))
  have hs : star (((cc.2.2.1 : ℂ) ^ 2)⁻¹) = ((cc.2.2.1 : ℂ) ^ 2)⁻¹ := by
    rw [star_inv₀, star_pow, star_natCast]
  have e : ∀ y, star (rightU cc y z) * rightU cc y z' =
      ((cc.2.2.1 : ℂ) ^ 2)⁻¹ ^ 2 * (star (edgeRep cc y z) * edgeRep cc y z') := fun y => by
    simp only [rightU, star_mul', hs]
    ring
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, edgeRep_orth hT]
  have hq : (litQ cc : ℂ) = ((cc.2.2.1 : ℂ) ^ 2) ^ 2 := by
    simp only [litQ, repDeg, Nat.cast_pow]
    ring
  split_ifs
  · rw [hq, ← mul_pow, inv_mul_cancel₀ hn, one_pow]
  · rw [mul_zero]

/-- **The encodings of the sorts are isometries**, `ι^* ι = 1`, when the edge table is complex Hadamard. -/
theorem sortIota_iso (hT : cexpTable cc * (cexpTable cc)ᴴ = (cc.2.2.1 : ℂ) • (1 : Matrix _ _ ℂ))
    (x : OddSort (2 ^ (cc.1 + 1))) :
    fmul (litQ cc) (litQ cc ^ sortK cc x) (litQ cc) (fadj (litQ cc ^ sortK cc x) (litQ cc) (sortIota cc x))
      (sortIota cc x) = fid (litQ cc) := by
  obtain ⟨s, u⟩ := x
  refine copyEnc_iso cc _ ?_ (sortK_ne_zero cc (s, u))
  intro z z'
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
  · exact rightU_orth hT z z'

/-! ### At the outcome of a certificate -/

section Certificate

open PlanarCounting.Statement (ExactFieldPresentation)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {c : SymPlGH.Decision.Run.SheetCode}
  {w : PrimCert} {P : PrimaryData F B}

/-- **The cyclic datum of a certificate is read from its exponent data**: its index, its number of colours and its
edge exponents are those of the certificate. -/
theorem cycOf_eq {cc' : CycCode} (hcc : cycOf c w = some cc') :
    cc'.1 = w.t ∧ cc'.2.2.1 = w.n ∧ cc'.2.2.2.1 = w.cExp := by
  simp only [cycOf, Option.some.injEq] at hcc
  subst hcc
  exact ⟨rfl, rfl, rfl⟩

/-- **The literal size of the cyclic datum is the order of the replica of the outcome**: `q = n^4`. -/
theorem litQ_eq_of_cert {cc' : CycCode} (hcc : cycOf c w = some cc') (hm : CertMatches w P) :
    litQ cc' = P.n ^ 4 := by
  show cc'.2.2.1 ^ repDeg cc' = P.n ^ 4
  rw [(cycOf_eq hcc).2.1, hm.2.2.1]
  rfl

/-- **The edge table of the cyclic datum is complex Hadamard** at the outcome of the certificate: it is the table `C`
of Theorem 11.1 read at `ζ = exp(2πi/2^t)` (`CertMatches`), complex Hadamard by `hadC`. -/
theorem cexpTable_hadamard {cc' : CycCode} [NeZero cc'.2.2.1] (hcc : cycOf c w = some cc')
    (hm : CertMatches w P) : cexpTable cc' * (cexpTable cc')ᴴ = (cc'.2.2.1 : ℂ) • (1 : Matrix _ _ ℂ) := by
  obtain ⟨ht, hn, he⟩ := cycOf_eq hcc
  have hn' : P.n = cc'.2.2.1 := hm.2.2.1.trans hn.symm
  have hentry : ∀ (x : Fin cc'.2.2.1) (y : Fin P.n),
      cexpTable cc' x (Fin.cast hn' y) = F.complexEmbedding (P.C (Fin.cast hn'.symm x) y) := by
    intro x y
    rw [hm.2.2.2.2.2.2.2.2.2.2.2.1, cexpTable, Matrix.of_apply, ht, he, hm.2.2.2.1, Fin.val_cast, Fin.val_cast]
  have hH := P.hadC.mul_conjTranspose
  ext x z
  have h := congrFun (congrFun hH (Fin.cast hn'.symm x)) (Fin.cast hn'.symm z)
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, smul_eq_mul] at h
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Fin.cast_inj] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← (finCongr hn').sum_comp]
  simp only [finCongr_apply, Matrix.conjTranspose_apply, hentry]
  rw [h, hn']

end Certificate

end SymPlGH.Decision.Compile.Bal.OddCol
