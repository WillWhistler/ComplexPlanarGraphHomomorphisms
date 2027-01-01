module

public import SymPlGH.Decision.Even.Open.SeedCert
public import SymPlGH.Decision.Branch.CycDenoteRight

/-!
# The cyclic datum read through a twisted embedding

Section 42 (every nonzero replicated placement `f` is included with its residue `k`; products of placements
with their residues give a listed placement up to scalar or give zero) and Theorem 11.1 (the edge of the cyclic datum
is `ζ^{cExp}`, and the slot `Z` is a Galois conjugate of `ζ`).

* `hslot_of_twist`, `exists_twist`: an embedding `ι` of the field of the cyclic datum into `ℂ` sending every element of
  complex value `ζ^k` to `Z^k` (`ζ = exp(2πi/2^t)`, `Z` the slot of `ζ`) sends the replica block of the edge to the
  Hadamard slot, and such an embedding exists at a passing certificate.
* `replicaPat_elim`: the replicated field of a pattern at a replica colour is the product of its values at the
  digits, raised to the digit exponents.
* `vertexField_left`, `vertexField_right`: through such an embedding, the product of the fields of a placement of
  labels is a nonzero multiple of a listed pair of the code whose residue is the sum of the grades.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open scoped BigOperators
open SymPlGH.Decision.Arithmetic (sortedWeight)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-! ### The twisted embedding -/

/-- **The Hadamard slot through a twisted embedding**: an embedding sending every element of complex value `ζ^k` to
`z^k` sends the replica block of the edge of the cyclic datum to the slot `H` of the laws of `ζ`. -/
theorem hslot_of_twist {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P) {Q : ℕ} {z : ℂ} {H : FM}
    (h : Cert.ZetaLaws w.t P.n Q w.cExp z H) (ι : P.cyclic.field.K →+* ℂ)
    (hι : ∀ (a : P.cyclic.field.K) (k : ℕ), P.cyclic.field.complexEmbedding a = zetaTwo w.t ^ k → ι a = z ^ k) :
    ∀ x y, x < Q → y < Q → H x y = ι (Cert.replicaBlock P x y) := by
  have npos : 0 < P.n := Nat.zero_lt_of_lt (P.row ⟨0, P.positive⟩).2.isLt
  intro x y hx hy
  have hd : ∀ i, Cert.digit P.n x i < P.n ∧ Cert.digit P.n y i < P.n := fun i =>
    ⟨Nat.mod_lt _ npos, Nat.mod_lt _ npos⟩
  have he : ∀ i, ι (Cert.cEntry P (Cert.digit P.n x i) (Cert.digit P.n y i)) =
      z ^ (w.cExp.getD (Cert.digit P.n x i) []).getD (Cert.digit P.n y i) 0 := by
    intro i
    unfold Cert.cEntry
    simp only [hd i, and_self, ↓reduceDIte]
    refine hι _ _ ?_
    change P.cycPres.field.complexEmbedding (P.cyclic.embed _) = _
    rw [cyc_embed, hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.1]
  have hz : z ^ 2 ^ w.t = 1 := h.primitive.pow_eq_one
  have key : ∀ s, z ^ (s % 2 ^ w.t) = z ^ s := fun s => by
    conv_rhs => rw [← Nat.mod_add_div s (2 ^ w.t), pow_add, pow_mul, hz, one_pow, mul_one]
  rw [h.entry x y hx hy, Cert.hExp, key, Cert.replicaBlock, map_list_prod, List.map_map, ← Cert.list_prod_pow_eq]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, map_pow, he i, ← pow_mul, mul_comm]

/-- **The twisted embedding of a passing certificate** (for Theorem 42.1): the Hadamard slot is the image of the replica
block of the edge, and every element of complex value `ζ^k` goes to `Z^k`. -/
theorem exists_twist {c : SheetCode} {s : Shape} {A : ℕ → FM} {L : List ℝ} {w : PrimCert} {P : PrimaryData F B}
    (hm : CertMatches w P) (hv : Cert.evenValid Cert.moreQ c (cycOf c w) s = true)
    (hl : (evenAug s (Cert.layOf s)).Lits L A) (hex : (evenAug s (Cert.layOf s)).Extra A) :
    ∃ ι : P.cyclic.field.K →+* ℂ,
      (∀ x y, x < (Cert.layOf s).P → y < (Cert.layOf s).P →
        (evenAug s (Cert.layOf s)).mat A (Cert.rolesOf s).hslot x y =
          ι (Cert.replicaBlock P x y)) ∧
      ∀ (a : P.cyclic.field.K) (k : ℕ), P.cyclic.field.complexEmbedding a = zetaTwo P.t ^ k →
        ι a = (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ k := by
  have hz : Cert.ZetaLaws w.t w.n (Cert.layOf s).P w.cExp
      ((evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0)
      ((evenAug s (Cert.layOf s)).mat A (Cert.rolesOf s).hslot) :=
    (Cert.entLaws_of_moreT (evenValid_moreT_of_moreQ' hv) hl hex).zeta
  rw [← hm.2.2.1] at hz
  have : FiniteDimensional ℚ P.cyclic.field.K := LinearEquiv.finiteDimensional P.cyclic.field.coordinates.symm
  obtain ⟨ι, hι⟩ := Cert.exists_embedding_twist P.cyclic.field.complexEmbedding.toRatAlgHom
    (Nat.pos_of_ne_zero (pow_ne_zero w.t two_ne_zero)) (Cert.zetaTwo_primitive w.t) hz.primitive
  have hι' : ∀ (a : P.cyclic.field.K) (k : ℕ), P.cyclic.field.complexEmbedding a = zetaTwo w.t ^ k →
      ι a = (evenAug s (Cert.layOf s)).mat A (Cert.entRolesOf s).zslot 0 0 ^ k := fun a k ha => hι a k ha
  exact ⟨ι, hslot_of_twist hm hz ι hι', fun a k ha => hι' a k (by rw [← hm.2.2.2.1]; exact ha)⟩

/-! ### Replicated fields -/

/-- The power of `z` at the optional sum of exponents is the product of the optional powers. -/
theorem foldr_bind_elim {M : Type*} [CommMonoidWithZero M] (z : M) : ∀ L : List (Option ℕ),
    (L.foldr (fun o acc => o.bind fun x => acc.map (x + ·)) (some 0)).elim 0 (fun e => z ^ e) =
      (L.map fun o => o.elim 0 (fun e => z ^ e)).prod
  | [] => by simp
  | o :: L => by
      have ih := foldr_bind_elim z L
      cases o with
      | none => simp
      | some x =>
          simp only [List.foldr_cons, Option.bind_some, List.map_cons, List.prod_cons, Option.elim]
          cases h : L.foldr (fun o acc => o.bind fun x => acc.map (x + ·)) (some 0) with
          | none =>
              rw [h] at ih
              simp only [Option.map_none, Option.elim] at ih ⊢
              rw [← ih, mul_zero]
          | some e =>
              rw [h] at ih
              simp only [Option.map_some, Option.elim] at ih ⊢
              rw [← ih, pow_add]

/-- **The replicated field of a pattern** at a replica colour is the product of its values at the four digits, raised
to the digit exponents `(1,1,1,3)`. -/
theorem replicaPat_elim {M : Type*} [CommMonoidWithZero M] (z : M) (n : ℕ) (f : Pat) (a : ℕ) :
    (Cert.replicaPat n f a).elim 0 (fun e => z ^ e) =
      ((List.range 4).map fun i => patVal z f (Cert.digit n a i) ^ sortedWeight i).prod := by
  rw [Cert.replicaPat, foldr_bind_elim, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have hw : sortedWeight i ≠ 0 := by unfold sortedWeight; split_ifs <;> norm_num
  simp only [Function.comp_apply, patVal]
  cases f.getD (Cert.digit n a i) none with
  | none => simp only [Option.map_none, Option.elim, zero_pow hw]
  | some e => simp only [Option.map_some, Option.elim, ← pow_mul, mul_comm]

/-! ### The fields of a placement -/

/-- A value of complex value `C · patVal ζ p x` reads `ι(C) · patVal Z p x` through a twisted embedding. -/
theorem twist_patVal {P : PrimaryData F B} (ι : P.cyclic.field.K →+* ℂ) (Z : ℂ)
    (hι : ∀ (a : P.cyclic.field.K) (k : ℕ), P.cyclic.field.complexEmbedding a = zetaTwo P.t ^ k → ι a = Z ^ k)
    {u : P.cyclic.field.K} {C : F.K} (hC : C ≠ 0) {p : Pat} {x : ℕ}
    (hu : P.cyclic.field.complexEmbedding u = F.complexEmbedding C * patVal (zetaTwo P.t) p x) :
    ι u = ι (P.cyclic.embed C) * patVal Z p x := by
  have hC' : P.cyclic.embed C ≠ 0 := (map_ne_zero P.cyclic.embed).mpr hC
  have hCe : F.complexEmbedding C ≠ 0 := (map_ne_zero F.complexEmbedding).mpr hC
  have hv : P.cyclic.field.complexEmbedding (u / P.cyclic.embed C) = patVal (zetaTwo P.t) p x := by
    rw [map_div₀, hu]
    change F.complexEmbedding C * _ / P.cycPres.field.complexEmbedding (P.cyclic.embed C) = _
    rw [cyc_embed]
    field_simp
  have e : u = P.cyclic.embed C * (u / P.cyclic.embed C) := by field_simp
  rw [e, map_mul]
  congr 1
  unfold patVal at hv ⊢
  cases hp : p.getD x none with
  | none =>
      rw [hp] at hv
      simp only [Option.elim] at hv ⊢
      rw [(map_eq_zero P.cyclic.field.complexEmbedding).mp hv, map_zero]
  | some k =>
      rw [hp] at hv
      exact hι _ k hv

/-- The induced left product over a concatenation is the product of the parts. -/
theorem indLeftProd_cons (P : PrimaryData F B) {α : Type}
    (ws : α → List (Fin P.lift.inducedPalette.leftFields.length)) (μ : α) (μs : List α) (x : Fin P.n) :
    indLeftProd P ((μ :: μs).flatMap ws) x = indLeftProd P (ws μ) x * indLeftProd P (μs.flatMap ws) x := by
  unfold indLeftProd
  rw [show (μ :: μs).flatMap ws = ws μ ++ μs.flatMap ws from rfl, List.map_append, List.prod_append]

/-- The induced right product over a concatenation is the product of the parts. -/
theorem indRightProd_cons (P : PrimaryData F B) {α : Type}
    (ws : α → List (Fin P.lift.inducedPalette.rightFields.length)) (μ : α) (μs : List α) (x : Fin P.n) :
    indRightProd P ((μ :: μs).flatMap ws) x = indRightProd P (ws μ) x * indRightProd P (μs.flatMap ws) x := by
  unfold indRightProd
  rw [show (μ :: μs).flatMap ws = ws μ ++ μs.flatMap ws from rfl, List.map_append, List.prod_append]

/-- A product of left fields of the cyclic presentation is the embedded induced left product. -/
theorem fields_prod_left (P : PrimaryData F B)
    (ws : Fin P.cycPres.leftFields.length → List (Fin P.lift.inducedPalette.leftFields.length))
    (hws : ∀ μ x, P.cycPres.leftFields.get μ x = P.cyclic.embed (indLeftProd P (ws μ) x)) (x : Fin P.n) :
    ∀ μs : List (Fin P.cycPres.leftFields.length),
      (μs.map fun μ => P.cycPres.leftFields.get μ x).prod = P.cyclic.embed (indLeftProd P (μs.flatMap ws) x)
  | [] => (map_one P.cyclic.embed).symm
  | μ :: μs => by
      rw [List.map_cons, List.prod_cons, hws, fields_prod_left P ws hws x μs]
      exact (map_mul P.cyclic.embed _ _).symm.trans
        (congrArg P.cyclic.embed (indLeftProd_cons P ws μ μs x).symm)

/-- A product of right fields of the cyclic presentation is the embedded induced right product. -/
theorem fields_prod_right (P : PrimaryData F B)
    (ws : Fin P.cycPres.rightFields.length → List (Fin P.lift.inducedPalette.rightFields.length))
    (hws : ∀ μ x, P.cycPres.rightFields.get μ x = P.cyclic.embed (indRightProd P (ws μ) x)) (x : Fin P.n) :
    ∀ μs : List (Fin P.cycPres.rightFields.length),
      (μs.map fun μ => P.cycPres.rightFields.get μ x).prod = P.cyclic.embed (indRightProd P (μs.flatMap ws) x)
  | [] => (map_one P.cyclic.embed).symm
  | μ :: μs => by
      rw [List.map_cons, List.prod_cons, hws, fields_prod_right P ws hws x μs]
      exact (map_mul P.cyclic.embed _ _).symm.trans
        (congrArg P.cyclic.embed (indRightProd_cons P ws μ μs x).symm)

/-- The sum of the sums of `ws μ` is the sum of their concatenation. -/
theorem sum_flatMap_eq {α : Type} (ws : α → List ℕ) :
    ∀ μs : List α, (μs.map fun μ => (ws μ).sum).sum = (μs.flatMap ws).sum
  | [] => rfl
  | μ :: μs => by
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, sum_flatMap_eq ws μs]

/-- The sum of the grades modulo `g` is the sum of all grades modulo `g`. -/
theorem sum_grades_mod {α : Type} (g : ℕ) (ws : α → List ℕ) (μs : List α) :
    (μs.map fun μ => (ws μ).sum % g).sum % g = (μs.flatMap ws).sum % g := by
  have h := sum_mod_map_mod g (μs.map fun μ => (ws μ).sum)
  rw [List.map_map] at h
  rw [← sum_flatMap_eq]
  exact h

/-- **The fields of a placement of the left shore** through a twisted embedding (Section 42: products of
placements with their residues give a listed placement up to scalar): a nonzero multiple of a listed pair of the
code whose residue is the sum of the grades. -/
theorem vertexField_left {c : SheetCode} {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P)
    (ι : P.cyclic.field.K →+* ℂ) (Z : ℂ)
    (hι : ∀ (a : P.cyclic.field.K) (k : ℕ), P.cyclic.field.complexEmbedding a = zetaTwo P.t ^ k → ι a = Z ^ k)
    {d : CycCode} (hd : cycOf c w = some d) (μs : List (Fin P.cycPres.leftFields.length)) :
    ∃ p < (Cert.shorePairs d false).length, ∃ C : ℂ, C ≠ 0 ∧
      (∀ x : Fin P.n, ι ((μs.map fun μ => P.cycPres.leftFields.get μ x).prod) =
        C * patVal Z ((Cert.shorePairs d false).getD p (0, [])).2 x.val) ∧
      ((Cert.shorePairs d false).getD p (0, [])).1 = (μs.map fun μ => P.cycPal.left_grade μ).sum % d.2.1 := by
  choose ws hws hgr using fun μ : Fin P.cycPres.leftFields.length => cycLeft_word P μ
  obtain ⟨μ₀, hv₀, hg₀⟩ := cycLeft_of_word P (μs.flatMap ws)
  obtain ⟨p, hp, C, hC, hval, hgr₀⟩ := datumLeft_spec hm μ₀
  have hd' : d = cycData w.couponExponent w.period w.t w.n w.cExp w.moments := by
    simp only [cycOf, Option.some.injEq] at hd
    exact hd.symm
  have hcode : Cert.shorePairs d false = codeLeft w := by subst hd'; rfl
  have hg : d.2.1 = Nat.gcd P.D.gradeOrder (2 ^ P.t) := by subst hd'; exact gradeMod_eq hm
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem (hcode ▸ hp)
  have hget : (Cert.shorePairs d false).getD i (0, []) = p := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hpi
  refine ⟨i, hi, ι (P.cyclic.embed C), (map_ne_zero ι).mpr ((map_ne_zero P.cyclic.embed).mpr hC), fun x => ?_, ?_⟩
  · have e : (μs.map fun μ => P.cycPres.leftFields.get μ x).prod = P.cycPres.leftFields.get μ₀ x := by
      rw [hv₀ x]
      exact fields_prod_left P ws hws x μs
    rw [e, hget]
    exact twist_patVal ι Z hι hC (hval x)
  · rw [hget, ← hgr₀, hg₀, hg]
    have e : (μs.map fun μ => P.cycPal.left_grade μ) =
        μs.map fun μ => ((ws μ).map fun m => m.val).sum % Nat.gcd P.D.gradeOrder (2 ^ P.t) :=
      List.map_congr_left fun μ _ => hgr μ
    rw [e, sum_grades_mod, List.map_flatMap]

/-- **The fields of a placement of the right shore** through a twisted embedding. -/
theorem vertexField_right {c : SheetCode} {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P)
    (ι : P.cyclic.field.K →+* ℂ) (Z : ℂ)
    (hι : ∀ (a : P.cyclic.field.K) (k : ℕ), P.cyclic.field.complexEmbedding a = zetaTwo P.t ^ k → ι a = Z ^ k)
    {d : CycCode} (hd : cycOf c w = some d) (μs : List (Fin P.cycPres.rightFields.length)) :
    ∃ p < (Cert.shorePairs d true).length, ∃ C : ℂ, C ≠ 0 ∧
      (∀ x : Fin P.n, ι ((μs.map fun μ => P.cycPres.rightFields.get μ x).prod) =
        C * patVal Z ((Cert.shorePairs d true).getD p (0, [])).2 x.val) ∧
      ((Cert.shorePairs d true).getD p (0, [])).1 = (μs.map fun μ => P.cycPal.right_grade μ).sum % d.2.1 := by
  choose ws hws hgr using fun μ : Fin P.cycPres.rightFields.length => cycRight_word P μ
  obtain ⟨μ₀, hv₀, hg₀⟩ := cycRight_of_word P (μs.flatMap ws)
  obtain ⟨p, hp, C, hC, hval, hgr₀⟩ := datumRight_spec hm μ₀
  have hd' : d = cycData w.couponExponent w.period w.t w.n w.cExp w.moments := by
    simp only [cycOf, Option.some.injEq] at hd
    exact hd.symm
  have hcode : Cert.shorePairs d true = codeRight w := by subst hd'; rfl
  have hg : d.2.1 = Nat.gcd P.D.gradeOrder (2 ^ P.t) := by subst hd'; exact gradeMod_eq hm
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem (hcode ▸ hp)
  have hget : (Cert.shorePairs d true).getD i (0, []) = p := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hpi
  refine ⟨i, hi, ι (P.cyclic.embed C), (map_ne_zero ι).mpr ((map_ne_zero P.cyclic.embed).mpr hC), fun x => ?_, ?_⟩
  · have e : (μs.map fun μ => P.cycPres.rightFields.get μ x).prod = P.cycPres.rightFields.get μ₀ x := by
      rw [hv₀ x]
      exact fields_prod_right P ws hws x μs
    rw [e, hget]
    exact twist_patVal ι Z hι hC (hval x)
  · rw [hget, ← hgr₀, hg₀, hg]
    have e : (μs.map fun μ => P.cycPal.right_grade μ) =
        μs.map fun μ => ((ws μ).map fun m => m.val).sum % Nat.gcd P.D.gradeOrder (2 ^ P.t) :=
      List.map_congr_left fun μ _ => hgr μ
    rw [e, sum_grades_mod, List.map_flatMap]

end SymPlGH.Decision.Even.Open
