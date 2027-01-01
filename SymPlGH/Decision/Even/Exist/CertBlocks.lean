module

public import SymPlGH.Decision.Even.Exist.CertNames
public import SymPlGH.Decision.Even.Exist.CouponNF

/-!
# The decomposition blocks of an even certificate

Section 42 (the decompositions `e_{c,l}` of the products of two remainders into names) and Theorem 42.2 (one name
is chosen for each class of simple summands, with native unitary decompositions). The names are complete
for the words of whole letters (`RemData.Complete`): each name sits isometrically in a word of whole letters, and every
minimal native projection of a word of whole letters is equivalent to the unit or to a name. Then every word of
remainders is dominated by words of whole letters (`RemData.dominated_word`), so its minimal native projections are
equivalent to the unit or to names (`RemData.classify`), and the identity of the word is a sum of native coisometries
onto names (`RemData.exists_blocks`): the blocks `e_k : X → H_{c_k}` with `∑ e_k† e_k = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C}

namespace RemData

variable (Q : RemData E) (wl : ℕ → Word) (nN n : ℕ)

/-- The words of whole letters among the first `n` letters. -/
abbrev WholeWords (n : ℕ) : Type := {W : Word // ∀ a ∈ W, a.1 < n}

/-- **The names are complete for the words of whole letters** (Theorem 42.2): every name sits isometrically in a word of
whole letters, and every minimal native projection of a word of whole letters is equivalent to the unit or to a
name. -/
structure Complete : Prop where
  occurs : ∀ r < nN, ∃ W : WholeWords n, ∃ u : Matrix (OldTable.flatObj E (expandW wl W.1)).X (Q.obj r).X ℂ,
    u ∈ (Q.obj r).Hom (OldTable.flatObj E (expandW wl W.1)) ∧ uᴴ * u = 1
  complete : ∀ W : WholeWords n, ∀ e : Matrix (OldTable.flatObj E (expandW wl W.1)).X
      (OldTable.flatObj E (expandW wl W.1)).X ℂ, (OldTable.flatObj E (expandW wl W.1)).IsMinimal e →
    Equivalent (OldTable.flatObj E (expandW wl W.1)) (OldTable.flatObj E []) e 1 ∨
      ∃ r < nN, Equivalent (OldTable.flatObj E (expandW wl W.1)) (OldTable.flatObj E (Q.host r)) e (Q.rproj r)

variable {Q wl nN n} (K : KindObjs D.residuePalette)

/-- The family of the objects of the words of whole letters. -/
abbrev wholeFam (E : EvenTableLetters D DL DR C) (wl : ℕ → Word) (n : ℕ) : WholeWords n → NativeObject D.residuePalette :=
  fun W => OldTable.flatObj E (expandW wl W.1)

/-- The flat join matrix of two words is an isometry. -/
theorem flatJoin_iso (V W : Word) :
    ((flatJoin E V W)ᴴ * flatJoin E V W : Matrix (WordAssign E.dim V × WordAssign E.dim W)
      (WordAssign E.dim V × WordAssign E.dim W) ℂ) = 1 := by
  rw [flatJoin, permMat_conjTranspose, permMat_mul, Equiv.self_trans_symm, permMat_refl]

/-- The unit object is dominated by the empty word of whole letters. -/
theorem unit_dominated : Dominated (unitObj D.residuePalette) (wholeFam E wl n) :=
  Dominated.of_isometry (B := wholeFam E wl n) ⟨[], fun _ h => absurd h List.not_mem_nil⟩ (flatUnitMat E)
    (flatUnit_mem E) flatUnitMat_iso

/-- The tensor product of the objects of two old words is dominated by the object of their concatenation. -/
theorem tensor_flat_dominated (Mi : MirrorData D.residuePalette) (V W : Word) :
    Dominated ((OldTable.flatObj E V).tensor (OldTable.flatObj E W)) (fun _ : Unit => OldTable.flatObj E (V ++ W)) :=
  Dominated.of_isometry () (flatJoin E V W) (flatJoin_mem E Mi V W) (flatJoin_iso V W)

/-- The tensor product of two words of whole letters is dominated by their concatenation. -/
theorem tensor_whole_dominated (Mi : MirrorData D.residuePalette) (W W' : WholeWords n) :
    Dominated ((wholeFam E wl n W).tensor (wholeFam E wl n W')) (wholeFam E wl n) := by
  have hc : ∀ a ∈ W.1 ++ W'.1, a.1 < n := fun a ha => (List.mem_append.1 ha).elim (W.2 a) (W'.2 a)
  refine (tensor_flat_dominated Mi (expandW wl W.1) (expandW wl W'.1)).reindex (fun _ => ⟨W.1 ++ W'.1, hc⟩)
    fun _ => ?_
  show OldTable.flatObj E (expandW wl (W.1 ++ W'.1)) = OldTable.flatObj E (expandW wl W.1 ++ expandW wl W'.1)
  rw [expandW_append]

/-- **A word of remainders is dominated by words of whole letters.** -/
theorem dominated_word (Mi : MirrorData D.residuePalette) (hL : Q.Letters wl nN n) (hC : Q.Complete wl nN n) :
    ∀ X : List ℕ, (∀ c ∈ X, c ≤ nN + 2 * n) →
      Dominated (wordObj (Q.family K).obj (X.map ELtr.rem)) (wholeFam E wl n)
  | [], _ => unit_dominated
  | c :: X, hX => by
    have ih := dominated_word Mi hL hC X fun c' hc' => hX c' (List.mem_cons_of_mem _ hc')
    have hc : Dominated ((Q.family K).obj (ELtr.rem c)) (wholeFam E wl n) := by
      rcases c with _ | r
      · exact unit_dominated
      · by_cases hr : r < nN
        · obtain ⟨W, u, hu, hiso⟩ := hC.occurs r hr
          exact Dominated.of_isometry (B := wholeFam E wl n) W u hu hiso
        · have hrn : r - nN < 2 * n := by have := hX (r + 1) List.mem_cons_self; omega
          obtain ⟨x, b, hx, hrb⟩ : ∃ x b, x < n ∧ r = pieceRem nN (x, b) := by
            refine ⟨(r - nN) / 2, decide ((r - nN) % 2 = 1), by omega, ?_⟩
            unfold pieceRem
            by_cases hb : (r - nN) % 2 = 1
            · simp only [hb, decide_true, ite_true]; omega
            · simp only [hb, decide_false, Bool.false_eq_true, ite_false]; omega
          have hhost : Q.host r = expandW wl [(x, b)] := by
            rw [hrb, hL.host x hx b]
            simp [expandW]
          have h1 : Dominated (Q.obj r) (fun _ : Unit => OldTable.flatObj E (Q.host r)) :=
            Dominated.of_isometry () (Q.inclO r) (Q.inclO_mem r) (Q.inclO_iso r)
          refine h1.reindex (fun _ => ⟨[(x, b)], fun a ha => by
            rw [List.mem_singleton.1 ha]; exact hx⟩) fun _ => ?_
          change OldTable.flatObj E (expandW wl [(x, b)]) = OldTable.flatObj E (Q.host r)
          rw [hhost]
    have ht := hc.tensor ih
    exact ht.trans fun p => tensor_whole_dominated Mi p.1 p.2

/-- **Every minimal native projection of a word of remainders is equivalent to the unit or to a name.** -/
theorem classify (Mi : MirrorData D.residuePalette) (hN : Q.Names nN) (hL : Q.Letters wl nN n)
    (hC : Q.Complete wl nN n)
    (X : List ℕ) (hX : ∀ c ∈ X, c ≤ nN + 2 * n)
    {e : Matrix (wordObj (Q.family K).obj (X.map ELtr.rem)).X (wordObj (Q.family K).obj (X.map ELtr.rem)).X ℂ}
    (he : (wordObj (Q.family K).obj (X.map ELtr.rem)).IsMinimal e) :
    Equivalent (wordObj (Q.family K).obj (X.map ELtr.rem)) (OldTable.flatObj E []) e 1 ∨
      ∃ r < nN, Equivalent (wordObj (Q.family K).obj (X.map ELtr.rem)) (OldTable.flatObj E (Q.host r)) e
        (Q.rproj r) := by
  classical
  have hdom := dominated_word K Mi hL hC X hX
  choose m qq hq _ hsum using fun W : WholeWords n => exists_decomposition Mi (wholeFam E wl n W)
  obtain ⟨W, k, hW⟩ := exists_equivalent_of_dominated Mi hdom he m qq hq hsum
  rcases hC.complete W (qq W k) (hq W k) with h | ⟨r, hr, h⟩
  · exact Or.inl (Equivalent.trans he.proj isMinimal_one_empty.proj hW h)
  · exact Or.inr ⟨r, hr, Equivalent.trans he.proj (hN.minimal r hr).proj hW h⟩

/-- **A minimal native projection of a word of remainders is the range of a native isometry from the unit or from a
name** (Lemma 14.20). -/
theorem exists_nameIsometry (Mi : MirrorData D.residuePalette) (hN : Q.Names nN) (hL : Q.Letters wl nN n)
    (hC : Q.Complete wl nN n) (X : List ℕ) (hX : ∀ c ∈ X, c ≤ nN + 2 * n)
    {f : Matrix (wordObj (Q.family K).obj (X.map ELtr.rem)).X (wordObj (Q.family K).obj (X.map ELtr.rem)).X ℂ}
    (hf : (wordObj (Q.family K).obj (X.map ELtr.rem)).IsMinimal f) :
    ∃ c : ℕ, c ≤ nN ∧ ∃ u : Matrix (wordObj (Q.family K).obj (X.map ELtr.rem)).X ((Q.family K).obj (ELtr.rem c)).X ℂ,
      u ∈ ((Q.family K).obj (ELtr.rem c)).Hom (wordObj (Q.family K).obj (X.map ELtr.rem)) ∧ uᴴ * u = 1 ∧
        u * uᴴ = f := by
  rcases classify K Mi hN hL hC X hX hf with ⟨w, hw, h₁, h₂⟩ | ⟨r, hr, w, hw, h₁, h₂⟩
  · refine ⟨0, Nat.zero_le _, wᴴ * flatUnitMat E, comp_mem (flatUnit_mem E) (adjoint_mem Mi hw), ?_, ?_⟩
    · calc (wᴴ * flatUnitMat E)ᴴ * (wᴴ * flatUnitMat E) = (flatUnitMat E)ᴴ * (w * wᴴ) * flatUnitMat E := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h₂, Matrix.mul_one, flatUnitMat_iso]
    · calc wᴴ * flatUnitMat E * (wᴴ * flatUnitMat E)ᴴ = wᴴ * (flatUnitMat E * (flatUnitMat E)ᴴ) * w := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = f := by rw [flatUnitMat_coiso, Matrix.mul_one, h₁]
  · refine ⟨r + 1, by omega, wᴴ * Q.inclO r, comp_mem (Q.inclO_mem r) (adjoint_mem Mi hw), ?_, ?_⟩
    · calc (wᴴ * Q.inclO r)ᴴ * (wᴴ * Q.inclO r) = (Q.inclO r)ᴴ * (w * wᴴ) * Q.inclO r := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h₂, Matrix.mul_assoc, Q.rproj_inclO, Q.inclO_iso]
    · calc wᴴ * Q.inclO r * (wᴴ * Q.inclO r)ᴴ = wᴴ * (Q.inclO r * (Q.inclO r)ᴴ) * w := by
            rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = (wᴴ * w) * (wᴴ * w) := by
            change wᴴ * Q.rproj r * w = _
            rw [← h₂]; simp only [Matrix.mul_assoc]
        _ = f := by rw [h₁, hf.proj.idem]

variable (Q) in
/-- **The decomposition blocks of a word of remainders are coisometries onto names** (Section 42 and
Theorem 42.2): native
maps
`e_k` from the word onto the unit or names with `∑ e_k† e_k = 1` and `e_k e_k† = 1`. -/
theorem exists_coblocks (Mi : MirrorData D.residuePalette) {wl : ℕ → Word} {nN n : ℕ} (hN : Q.Names nN)
    (hL : Q.Letters wl nN n) (hC : Q.Complete wl nN n) (X : List ℕ) (hX : ∀ c ∈ X, c ≤ nN + 2 * n) :
    ∃ (m : ℕ) (code : Fin m → ℕ) (e : ∀ k, Matrix (wordObj (Q.family K).obj [ELtr.rem (code k)]).X
        (wordObj (Q.family K).obj (X.map ELtr.rem)).X ℂ),
      (∀ k, code k ≤ nN) ∧
      (∀ k, e k ∈ (wordObj (Q.family K).obj (X.map ELtr.rem)).Hom (wordObj (Q.family K).obj [ELtr.rem (code k)])) ∧
      ∑ k, (e k)ᴴ * e k = 1 ∧ ∀ k, e k * (e k)ᴴ = 1 := by
  obtain ⟨m, f, hf, -, hsum⟩ := exists_decomposition Mi (wordObj (Q.family K).obj (X.map ELtr.rem))
  choose code hcode u hu huu huu' using fun k => Q.exists_nameIsometry K Mi hN hL hC X hX (hf k)
  refine ⟨m, code, fun k => runit ((Q.family K).obj (ELtr.rem (code k))) * (u k)ᴴ, hcode,
    fun k => comp_mem (adjoint_mem Mi (hu k)) (runit_mem _), ?_, fun k => ?_⟩
  · rw [← hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (runit _)ᴴ, runit_iso,
      Matrix.one_mul, huu']
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (u k)ᴴ, huu k,
      Matrix.one_mul, runit_coiso]

/-- **The decomposition blocks of a word of remainders** (Section 42 and Theorem 42.2): native
coisometries `e k` from the
word onto
the unit or names, `e k : X → H_{c_k}` (the word of one remainder `[c_k]`), with `∑ e_k† e_k = 1`. -/
theorem exists_blocks (Mi : MirrorData D.residuePalette) (hN : Q.Names nN) (hL : Q.Letters wl nN n)
    (hC : Q.Complete wl nN n) (X : List ℕ) (hX : ∀ c ∈ X, c ≤ nN + 2 * n) :
    ∃ (m : ℕ) (code : Fin m → ℕ) (e : ∀ k, Matrix (wordObj (Q.family K).obj [ELtr.rem (code k)]).X
        (wordObj (Q.family K).obj (X.map ELtr.rem)).X ℂ),
      (∀ k, code k ≤ nN) ∧
      (∀ k, e k ∈ (wordObj (Q.family K).obj (X.map ELtr.rem)).Hom (wordObj (Q.family K).obj [ELtr.rem (code k)])) ∧
      ∑ k, (e k)ᴴ * e k = 1 := by
  obtain ⟨m, code, e, hcode, hmem, hsum, -⟩ := Q.exists_coblocks K Mi hN hL hC X hX
  exact ⟨m, code, e, hcode, hmem, hsum⟩

end RemData

end SymPlGH.Decision.Even.Exist
