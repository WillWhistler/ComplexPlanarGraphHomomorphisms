module

public import SymPlGH.Paper.Section14PlusDiscDirectionsBank
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBankLFull
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeBankLFinite
public import SymPlGH.Even.Direct.Route.RouteProbeRowBankL
public import SymPlGH.Evaluation.Odd.Record.ProbeBankFull

/-!
# The local matrices of the values at the lifts lie in finitely many lines

The shapes of Rule 1 in the proof of Lemma 14.36, read at the level of values (Lemmas 14.23, 14.24 and 14.37).

* `rays_finite_of_complexRays`: matrices over a subfield of `ℂ` whose complex images lie on finitely many complex rays
  lie on finitely many rays over the field.
* `RecordDatum.GenFamily.realised_rays_finite_of_compression`: the matrices between two words realised by rooted
  diagrams of a family lie on finitely many rays, when the generators of the family are the compressions of the readings
  of a full alphabet of finite type.
* `MultLines.lmatML`: the local matrix of a matrix, as a linear map.
* `LiftedLetters.exists_lmatBankL_of_familyCompression`: at input and output words of length at most `N`, the local
  matrices of the values at the lifts at the label and the twist `1` lie in the lines of one finite family.
* `plusLMatBankL`: the same at the typed datum of the expansion `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-- **Matrices whose complex images lie on finitely many complex rays lie on finitely many rays over the field**: two
of them on one complex ray lie on one ray over the field, the ratio of two of their entries being a value of the
embedding. -/
theorem rays_finite_of_complexRays {K : Type} [Field K] (φ : K →+* ℂ) {α β : Type}
    (S : Set (Matrix β α K)) (hS : (projectiveRay ℂ '' ((fun W => W.map φ) '' S)).Finite) :
    (projectiveRay K '' S).Finite := by
  classical
  let pick : Submodule ℂ (Matrix β α ℂ) → Submodule K (Matrix β α K) := fun r =>
    if h : ∃ W ∈ S, projectiveRay ℂ (W.map φ) = r then projectiveRay K (Classical.choose h) else ⊥
  apply (hS.image pick).subset
  rintro _ ⟨W, hW, rfl⟩
  refine ⟨projectiveRay ℂ (W.map φ), ⟨W.map φ, ⟨W, hW, rfl⟩, rfl⟩, ?_⟩
  have h : ∃ W' ∈ S, projectiveRay ℂ (W'.map φ) = projectiveRay ℂ (W.map φ) := ⟨W, hW, rfl⟩
  simp only [pick, h, ↓reduceDIte]
  obtain ⟨-, hW'⟩ := Classical.choose_spec h
  obtain ⟨x, hx⟩ := (projectiveRay_eq_iff ℂ _ _).mp hW'
  have hpt : ∀ a b, (x : ℂ) * φ (Classical.choose h a b) = φ (W a b) := fun a b => by
    have := congrFun (congrFun hx a) b
    simpa [Units.smul_def] using this
  by_cases h0 : Classical.choose h = 0
  · have hW0 : W = 0 := by
      ext a b
      have := hpt a b
      rw [h0, Matrix.zero_apply, map_zero, mul_zero, eq_comm, map_eq_zero_iff _ φ.injective] at this
      exact this
    rw [h0, hW0]
  · obtain ⟨a, b, hab⟩ : ∃ a b, Classical.choose h a b ≠ 0 := by
      have hn : ¬ ∀ a b, Classical.choose h a b = 0 := fun hall => h0 (Matrix.ext hall)
      obtain ⟨a, ha⟩ := not_forall.mp hn
      obtain ⟨b, hb⟩ := not_forall.mp ha
      exact ⟨a, b, hb⟩
    set d := W a b / Classical.choose h a b with hd
    have hxd : (x : ℂ) = φ d := by
      have := hpt a b
      rw [hd, map_div₀, ← this]
      field_simp [(map_ne_zero φ).mpr hab]
    have hWd : W = d • Classical.choose h := by
      ext a' b'
      apply φ.injective
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, ← hxd, hpt a' b']
    have hd0 : d ≠ 0 := by
      intro e0
      have := x.ne_zero
      rw [hxd, e0, map_zero] at this
      exact this rfl
    exact ((congrArg (projectiveRay K) hWd).trans (projectiveRay_smul_nonzero K d hd0 _)).symm

/-- **A set on finitely many rays lies in the lines of one finite family**: every member is a scalar multiple of a
member of the family. -/
theorem exists_lineFamily_of_rays_finite {K V : Type} [Field K] [AddCommGroup V] [Module K V] (S : Set V)
    (hS : (projectiveRay K '' S).Finite) :
    ∃ (nb : ℕ) (brep : Fin nb → V), ∀ x ∈ S, ∃ (i : Fin nb) (c : K), x = c • brep i := by
  classical
  let gen : Submodule K V → V := fun r => if h : ∃ y, projectiveRay K y = r then Classical.choose h else 0
  let e := hS.toFinset.equivFin
  refine ⟨hS.toFinset.card, fun i => gen (e.symm i).1, fun x hx => ?_⟩
  have hmem : projectiveRay K x ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨x, hx, rfl⟩
  refine ⟨e ⟨projectiveRay K x, hmem⟩, ?_⟩
  show ∃ c : K, x = c • gen (e.symm (e ⟨projectiveRay K x, hmem⟩)).1
  rw [Equiv.symm_apply_apply]
  have hex : ∃ y, projectiveRay K y = projectiveRay K x := ⟨x, rfl⟩
  have hg : gen (projectiveRay K x) = Classical.choose hex := by simp only [gen, dite_eq_left hex]
  have hy : x ∈ projectiveRay K (Classical.choose hex) := by
    rw [Classical.choose_spec hex]
    exact Submodule.mem_span_singleton_self x
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨c, by rw [hg, hc]⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum.GenFamily

variable (G : R.GenFamily)

/-- **The matrices between two words realised in a family lie on finitely many rays** when the generators of the
family are the compressions of the readings of a full alphabet of finite type, by isometries, every full generator
rooted and the two-sided ones two-sided (Lemma 14.24: the compressed reading of a rooted diagram is the compression of
its full reading). -/
theorem realised_rays_finite_of_compression (df : Option (Fin R.letters) → ℕ)
    (κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ) (iso : ∀ a, (κl a)ᴴ * κl a = 1)
    (readf : ∀ {X Y : R.TWord}, G.Gen X Y → Word.Mat df X Y)
    (hFT : ∀ X Y : R.TWord, (projectiveRay ℂ '' Set.range
      ((readAlphabet G.Gen df readf).read' : Diagram G.Gen X Y → _)).Finite)
    (gen : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      G.read g = (wordCompression R.tensorsR.dim df κl Y)ᴴ * readf g * wordCompression R.tensorsR.dim df κl X)
    (rooted : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      projW R.tensorsR.dim df κl Y * readf g * projW R.tensorsR.dim df κl X = projW R.tensorsR.dim df κl Y * readf g)
    (twoSided : ∀ {X Y : R.TWord} (g : G.Gen X Y), G.two g →
      projW R.tensorsR.dim df κl Y * readf g = readf g * projW R.tensorsR.dim df κl X)
    (U V : List (Fin R.letters)) :
    (projectiveRay L.K '' {W : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim U) L.K |
      G.RealisedAs (R.eF U) (R.eF V) W}).Finite := by
  classical
  have cd := compress_diagram (dc := R.tensorsR.dim) iso (fun g => G.read g) readf (fun g => G.two g) gen rooted
    twoSided
  let Ψ : Word.Mat df (.tensor (.letter none) (listWord U)) (.tensor (.letter none) (listWord V)) →ₗ[ℂ]
      Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim U) ℂ :=
    { toFun := fun F => (compressLin (R := R) df κl F).submatrix (R.eF V).symm (R.eF U).symm
      map_add' := fun F F' => by rw [map_add]; rfl
      map_smul' := fun t F => by rw [map_smul]; rfl }
  apply rays_finite_of_complexRays L.complexEmbedding
  apply (rays_finite_map _ (hFT _ _) Ψ).subset
  apply Set.image_mono
  rintro _ ⟨W, ⟨D, hD, hread⟩, rfl⟩
  refine ⟨_, ⟨D, rfl⟩, ?_⟩
  have e1 := (cd.2 D hD).1
  have e2 : compressLin (R := R) df κl ((readAlphabet G.Gen df readf).read' D) = G.alphabet.read' D := e1.symm
  change (compressLin (R := R) df κl ((readAlphabet G.Gen df readf).read' D)).submatrix (R.eF V).symm
    (R.eF U).symm = W.map L.complexEmbedding
  rw [e2, hread]
  ext a b
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]

end RecordDatum.GenFamily

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The local matrix of a matrix between two words, as a linear map.** -/
def lmatML (u v : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K →ₗ[L.K] M.LMat where
  toFun := ML.lmatM
  map_add' V W := by
    have hc : ∀ {w : List (Fin R.letters)} (q : M.BasisIdx w) (y y' : R.Reg × WordIdx R.letterDim w → L.K),
        ML.basisCoef q (y + y') = ML.basisCoef q y + ML.basisCoef q y' := fun q y y' => by
      have h := ML.basisCoef_finsetSum q (Finset.univ : Finset (Fin 2)) ![y, y']
      simpa [Fin.sum_univ_two] using h
    funext p r
    simp only [lmatM, Pi.add_apply]
    split_ifs with hu hv
    · simp only [basisRow, Matrix.add_mulVec, hc]
    · simp
    · simp
  map_smul' a V := by
    funext p r
    simp only [lmatM, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs with hu hv
    · simp only [basisRow, Matrix.smul_mulVec, ML.basisCoef_smul]
    · simp
    · simp

end MultLines

namespace LiftedLetters

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

variable (ML : MultLines M hsize)

variable (mat A readers hreaders) in
/-- **A finite family of lines of the local matrices at the lifts** at the input and output words of length at most
`N`: the local matrix of the value at the lifts at the label and the twist `1` of every node with such words, at every
right lift and labelling, is a scalar multiple of a member of the family. -/
def LMatBankL (N : ℕ) : Prop :=
  ∃ (nb : ℕ) (brep : Fin nb → M.LMat),
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e), u.length ≤ N →
      v.length ≤ N → ∃ (i : Fin nb) (c : L.K),
        ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * 1) ρ e ℓ 1 1) = c • brep i

/-- **The local matrices at the lifts at bounded words lie in the lines of one finite family, from a full alphabet of
finite type of a family** (Lemmas 14.23, 14.24 and 14.37): when the generators of the family are the compressions of
the readings of a full alphabet of finite type, by isometries, every full generator rooted and the two-sided ones
two-sided, and the values at the unit are realised in the family in the coordinates of the untyped words at their
lifts. The values at the label and the twist `1` are then realised on the typed words; at each of the finitely many
pairs of typed words of bounded length the realised matrices lie on finitely many rays, and so do their local
matrices. -/
theorem exists_lmatBankL_of_familyCompression [Fintype H] (G : R.GenFamily) (df : Option (Fin R.letters) → ℕ)
    (κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ) (iso : ∀ a, (κl a)ᴴ * κl a = 1)
    (readf : ∀ {X Y : R.TWord}, G.Gen X Y → Word.Mat df X Y)
    (hFT : ∀ X Y : R.TWord, (projectiveRay ℂ '' Set.range
      ((readAlphabet G.Gen df readf).read' : Diagram G.Gen X Y → _)).Finite)
    (gen : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      G.read g = (wordCompression R.tensorsR.dim df κl Y)ᴴ * readf g * wordCompression R.tensorsR.dim df κl X)
    (rooted : ∀ {X Y : R.TWord} (g : G.Gen X Y),
      projW R.tensorsR.dim df κl Y * readf g * projW R.tensorsR.dim df κl X = projW R.tensorsR.dim df κl Y * readf g)
    (twoSided : ∀ {X Y : R.TWord} (g : G.Gen X Y), G.two g →
      projW R.tensorsR.dim df κl Y * readf g = readf g * projW R.tensorsR.dim df κl X)
    (hA : TwistLaws R A act)
    (hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
      G.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ))
    (N : ℕ) : T.LMatBankL mat A readers hreaders ML N := by
  classical
  let wordOf : (Σ k : Fin (N + 1), Fin k → Fin n) → List (Fin n) := fun w => List.ofFn w.2
  have hword : ∀ u : List (Fin n), u.length ≤ N → ∃ w, wordOf w = u := fun u hu =>
    ⟨⟨⟨u.length, Nat.lt_succ_of_le hu⟩, u.get⟩, List.ofFn_get u⟩
  let J := ((Σ k : Fin (N + 1), Fin k → Fin n) × H) × ((Σ k : Fin (N + 1), Fin k → Fin n) × H)
  let Sj : J → Set M.LMat := fun j =>
    ML.lmatML (T.word (wordOf j.1.1) j.1.2) (T.word (wordOf j.2.1) j.2.2) ''
      {W | G.RealisedAs (R.eF (T.word (wordOf j.1.1) j.1.2)) (R.eF (T.word (wordOf j.2.1) j.2.2)) W}
  have hfin : (projectiveRay L.K '' ⋃ j, Sj j).Finite := by
    rw [Set.image_iUnion]
    exact Set.finite_iUnion fun j => rays_finite_map _
      (G.realised_rays_finite_of_compression df κl iso readf hFT gen rooted twoSided _ _) _
  obtain ⟨nb, brep, hb⟩ := exists_lineFamily_of_rays_finite _ hfin
  refine ⟨nb, brep, fun ρ u v e ℓ hu hv => ?_⟩
  obtain ⟨wu, rfl⟩ := hword u hu
  obtain ⟨wv, rfl⟩ := hword v hv
  rw [mul_one]
  exact hb _ (Set.mem_iUnion.mpr ⟨((wu, leftLift T.σ (wordOf wu) ρ), (wv, leftLift T.σ (wordOf wv) ρ)), _,
    T.realisedAs_typedVal_oneIn G hA ρ e ℓ (hreal ρ e ℓ), rfl⟩)

end LiftedLetters

/-! ## The labels along a map of coupon types -/

namespace Expr

variable {n : ℕ} {S S' : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **Every labelling of an expression carried along a map of coupon types is carried from a labelling.** -/
theorem labelsMap_surjective (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Function.Surjective (labelsMap G readers f hin hout e)
  | _, _, coupon k => fun g =>
      ⟨cast (labels_cast G readers (hin k) (hout k) (coupon (f k))) g, (cast_cast _ _ g).trans (cast_eq _ g)⟩
  | _, _, id _ => fun ℓ => ⟨ℓ, rfl⟩
  | _, _, read _ => fun ℓ => ⟨ℓ, rfl⟩
  | _, _, comp e e' => fun ℓ => by
      obtain ⟨a, ha⟩ := labelsMap_surjective f hin hout e ℓ.2.1
      obtain ⟨b, hb⟩ := labelsMap_surjective f hin hout e' ℓ.2.2
      exact ⟨(ℓ.1, a, b), by simp only [labelsMap, ha, hb]; rfl⟩
  | _, _, tensor e e' => fun ℓ => by
      obtain ⟨a, ha⟩ := labelsMap_surjective f hin hout e ℓ.2.1
      obtain ⟨b, hb⟩ := labelsMap_surjective f hin hout e' ℓ.2.2
      exact ⟨(ℓ.1, a, b), by simp only [labelsMap, ha, hb]; rfl⟩

end Expr

end SymPlGH.Evaluation.Odd.Record

/-! ## The even datum with twisted values and the route -/

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.CopyPartition FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The local matrices at the lifts of the even datum with twisted values lie in the lines of one finite family at
every bound of the words** (Section 13 and Lemmas 14.23, 14.24 and 14.37): when the full alphabet of the datum's
generators and the twists `A_t = ιᴴ Â_t ι` has finite type, the twists `Â_t` commute with the regular projection, and
the values at the unit are realised in the family of the datum's generators and the twists in the coordinates of the
untyped words at their lifts. -/
theorem lmatBankL_of_twFullFiniteType (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {Tw : Type} {Â : Tw → Matrix (C.family.Tup C.sort) (C.family.Tup C.sort) ℂ}
    (hÂ : ∀ t, Â t * (C.resolution.ι * C.resolution.ιᴴ) = C.resolution.ι * C.resolution.ιᴴ * Â t)
    {tw : Tw → Matrix (Fin C.rank) (Fin C.rank) ℂ} (htw : ∀ t, tw t = C.resolution.ιᴴ * Â t * C.resolution.ι)
    (hFT : ∀ X Y : (C.datum f conj).TWord, (projectiveRay ℂ '' Set.range
      ((C.twFullAlphabet f conj Â).read' : Diagram ((C.datum f conj).TwGen Tw) X Y → _)).Finite)
    {laws : (C.datum f conj).Laws} {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] [Fintype H] (T : LiftedLetters (C.datum f conj) n H)
    {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    {A : H → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K} {act : H → (C.datum f conj).Perms →
      (C.datum f conj).Perms} {readers : Fin n → ℕ}
    {hreaders : ∀ l a, (C.datum f conj).readerCount (T.lo l a) = readers a} (hA : TwistLaws (C.datum f conj) A act)
    (hreal : ∀ (ρ : H) {u v : List (Fin n)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers e),
      ((C.datum f conj).twFamily tw).RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (T.unitL laws mat A readers hreaders ρ e ℓ))
    (N : ℕ) : T.LMatBankL mat A readers hreaders ML N :=
  T.exists_lmatBankL_of_familyCompression ML ((C.datum f conj).twFamily tw) (C.fullDim f conj) (C.fullKappa f conj)
    (C.fullKappa_iso f conj) (C.twFullRead f conj Â) hFT (C.twFullRead_gen hf htw) (C.twFullRead_rooted hÂ)
    (C.twFullRead_twoSided hÂ) hA hreal N

end EvenDatumCore

section RouteTwisted

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)

/-- **The local matrices at the lifts of the route with twisted values lie in the lines of one finite family**
(Section 13 and Lemmas 14.23, 14.24 and 14.37): over a datum of the typed names, at the lifted letters of the route,
the untyped signature, the twists `A_t` read in `ℂ` as `ιᴴ Â_t ι` with `Â_t` commuting with the regular projection,
when the full alphabet with the twists has finite type, at the input and output words of length at most `N`. -/
theorem routeTwisted_lmatBankL (laws : (C.datum f conj).Laws) {M : MoritaLines (C.datum f conj) laws}
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (C₀ : EvenDatumCore K' e names dimOf)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (φ : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φ x) = e x)
    (hlift : ∀ (k : Fin C₀.coupons) (ρ : Equiv.Perm V), ∃ c : Fin C.coupons,
      C.couponWords c = (typedWord s ((C₀.couponWords k).1.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).1.map (canonLetter names)))⁻¹ * ρ),
        typedWord s ((C₀.couponWords k).2.map (canonLetter names))
          ((LiftedCodes.walk s ((C₀.couponWords k).2.map (canonLetter names)))⁻¹ * ρ)) ∧
      C.couponTable c = C₀.couponTable k)
    (hret : ∀ (j : Fin (2 * names.length)) (l l' : Equiv.Perm V), ∃ c : Fin C.coupons,
      C.couponWords c = ([typedLetter s (untypedLetter j) l], [typedLetter s (untypedLetter j) l']) ∧
      C.couponTable c = fun o i => if o = i then 1 else 0)
    {Â : Equiv.Perm V → Matrix (C.family.Tup C.sort) (C.family.Tup C.sort) ℂ}
    (hÂ : ∀ t, Â t * (C.resolution.ι * C.resolution.ιᴴ) = C.resolution.ι * C.resolution.ιᴴ * Â t)
    (hFT : ∀ X Y : (C.datum f conj).TWord, (projectiveRay ℂ '' Set.range
      ((C.twFullAlphabet f conj Â).read' : Diagram ((C.datum f conj).TwGen (Equiv.Perm V)) X Y → _)).Finite)
    {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
    (hA : ∀ t, (A t).map L.complexEmbedding = C.resolution.ιᴴ * Â t * C.resolution.ι)
    {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms} (hTw : TwistLaws (C.datum f conj) A act)
    (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a) (N : ℕ) :
    (routeLifted C f conj s).LMatBankL (routeMat C₀ f conj) A readers hreaders ML N :=
  C.lmatBankL_of_twFullFiniteType hf hÂ (tw := fun t => C.resolution.ιᴴ * Â t * C.resolution.ι) (fun _ => rfl)
    hFT ML (routeLifted C f conj s) hTw
    (fun ρ _ _ E ℓ => realisedAs_routeTwistedUnitL C s laws C₀ mate hf₀ hf φ hφ hlift hret hA readers hreaders ρ E ℓ)
    N

end RouteTwisted

end SymPlGH.Record.Direct

/-! ## The typed datum of the route and the expansion -/

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
  SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The permutations of the lifts of the letters. -/
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
/-- The copy reorders of the frame of the route, read in `ℂ`. -/
local notation "𝐀̂" => copyReorder (routeCodes X) (routeSort X)
  (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X))

section Typed

variable (cpn : ℕ) (words : Fin cpn → Word × Word) (table : Fin cpn → List ℕ → List ℕ → (routeLetters X).K.K)
  (alg : ∀ x, IsAlgebraic ℚ ((routeLetters X).K.complexEmbedding x))

/-- **The local matrices at the lifts of a typed datum of the route lie in the lines of one finite family** at the
matrices of an untyped datum whose typed coupons are those of the typed datum (Lemmas 14.23, 14.24 and 14.37): when
its coupons are zero or bank members, at a finite raw type of the cyclic presentation, at the twists read in `ℂ` as the
copy reorders of the frame, at the input and output words of length at most `N`. -/
theorem typedRouteAt_twistedLMatBankL
    (C₀ : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding (routeKeyData X R).names
      (routeTable X R).alphabet.dim) (H' : TypedCouponsOf (typedRouteAt X R cpn words table alg) 𝐬 C₀)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (hf : ∀ z ∈ (typedRouteAt X R cpn words table alg).complexData.entries,
      (routeLetters X).K.complexEmbedding (𝐟 z) = z)
    (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : (typedRouteAt X R cpn words table alg).CouponsZeroOrMem D.residuePalette (routeLetters X).ι period 𝐟 𝐜
      (typedCodePl X R cpn words table alg) (routeNamePl X R (routeLetters X).ι (routeLetters X).ι_emb))
    {laws : ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Laws}
    {M : MoritaLines ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜) laws} {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize)
    {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Reg
      ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Reg (routeLetters X).K.K}
    (hA : ∀ t, (A t).map (routeLetters X).K.complexEmbedding =
      (typedRouteAt X R cpn words table alg).resolution.ιᴴ *
        @id (Matrix ((typedRouteAt X R cpn words table alg).family.Tup (typedRouteAt X R cpn words table alg).sort)
          ((typedRouteAt X R cpn words table alg).family.Tup (typedRouteAt X R cpn words table alg).sort) ℂ) (𝐀̂ t) *
        (typedRouteAt X R cpn words table alg).resolution.ι)
    {act : Equiv.Perm (ClassVariant D DL DR C) → ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Perms →
      ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).Perms}
    (hTw : TwistLaws ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜) A act)
    (readers : Fin (2 * (routeKeyData X R).names.length) → ℕ)
    (hreaders : ∀ l a, ((typedRouteAt X R cpn words table alg).datum 𝐟 𝐜).readerCount
      ((routeLifted (typedRouteAt X R cpn words table alg) 𝐟 𝐜 𝐬).lo l a) = readers a) (N : ℕ) :
    (routeLifted (typedRouteAt X R cpn words table alg) 𝐟 𝐜 𝐬).LMatBankL (routeMat C₀ 𝐟 𝐜) A readers hreaders
      ML N :=
  routeTwisted_lmatBankL (typedRouteAt X R cpn words table alg) 𝐬 laws ML C₀
    (tablePerm_dual D DL DR C X.fixed X.finite) hf₀ hf (RingHom.id _) (fun _ => rfl) H'.lift H'.retype
    (Â := 𝐀̂) (fun t => copyReorder_range (routeCodes X) (routeSort X)
      (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)) (routeResolution X) t)
    (typedRouteAt_twRays_finite X R cpn words table alg hf Cp finite hcoupon) hA hTw readers hreaders N

end Typed

section Plus

set_option backward.isDefEq.respectTransparency false

variable (ex : List PlusKey)

/-- The coupon count of the typed datum of the expansion. -/
local notation "𝐧𝐓" =>
  Fintype.card (TypedCoupon (ClassVariant D DL DR C) (plusCore X R ex).coupons (routeKeyData X R).names)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **The local matrices at the lifts of the expansion lie in the lines of one finite family** (Lemmas 14.23, 14.24
and 14.37 at `D⁺`): when the coupons of the typed datum of the expansion are zero or bank members, at a finite raw type
of the cyclic presentation, the local matrices of the values at the lifts of the typed datum of the expansion, at the
coupon matrices of its untyped datum, its twists and its lines, at the label and the twist `1`, at the input and output
words of length at most `N`, are scalar multiples of the members of one finite family. -/
theorem plusLMatBankL (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (N : ℕ) :
    (𝐓𝐋𝐔).LMatBankL (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusMLs X R ex) N :=
  typedRouteAt_twistedLMatBankL X R 𝐧𝐓 (plusTypedWords X R ex) (plusTypedTable X R ex)
    (plusCore X R ex).table_algebraic (plusCore X R ex) (plusTypedCouponsOf X R ex)
    (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) Cp finite hcoupon (plusMLs X R ex)
    (A := plusTwist X R ex)
    (embMat_typedTwist (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X) (routeSort_full X)
      (routeFamily_cross_algebraic X) (routeResolution_algebraic X) (routeLabelled_carrier_algebraic X R)
      (routeLabelled_reader_algebraic X R) (routeLabelled_readerDual_algebraic X R) 𝐧𝐓 (plusTypedWords X R ex)
      (plusTypedTable X R ex) (plusCore X R ex).table_algebraic (routeActualsAt X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (fun t i j => rangeSection_spec _ (routeTwistMem X t i j)))
    (plusTwist_laws X R ex) (𝐫𝐝) (𝐡𝐫) N

end Plus

end SymPlGH.Paper.Section14Record
