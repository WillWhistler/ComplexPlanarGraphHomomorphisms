module

public import SymPlGH.Evaluation.Ordinary.Record.PhysGradeLegs
public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreAlgEntries
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardGradeMaps
public import SymPlGH.Evaluation.Ordinary.Record.RecordTablesAvg
public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgIdentity
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The coefficients of the frames and the entries of the fibre tables in a subfield

Lemma 17.27 (the record field contains the entries of the tables).

Let `K` be a subfield of `ℂ` closed under conjugation. The configured data with code legs of an atom read their family
from the controlled projectors at the ports, the generated map of the coupon and the reader of a letter
(`cfgKind`, `cfgKindG`): when these, and along the suffixes of the words of the atom the tensor maps of a one-letter
list with the rest and the fibres of their joinings, have their entries in `K`, so does the family at every point of
the legs (`cfgKind_Ψ_entriesIn`, `cfgKindG_Ψ_entriesIn`). On the physical record tables with the controlled projectors
as readers and their support controls as the controls of the supports at the readers and at the grades
(`physKindG_Ψ_entriesIn`), this holds when the fibres of the coupon maps, the components of the controlled projectors
and of the support controls and the fibres of the unitors of the letters have their entries in `K`. Then every
coefficient of the projected families of the atoms, in Kronecker coordinates, lies in `K` when the reader projectors
of the support controls are the projectors of the tags (`coef_mem_of_entriesIn`), so a field whose embedding reaches
`K` holds them (`coefInclusion_of_entriesIn`), and the coupon matrices and the tag matrices of the fibre tables, with
the remaining part of a read projection or without, have their entries in `K` (`recMat_entriesIn`, `recTag_entriesIn`,
`recTagA_entriesIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section KindIn

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {K : Subfield ℂ} {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) (σ' : Fin T.letters → ι)
  (rq : ∀ y : Fin T.letters, Mat F.dim (ofList (someL σ') [y]) (.tensor (ofList (someL σ') [y]) (kWord (ι := ι) 1)))
  (hrq : ∀ y, RReal (rq y))
  (Qc : ∀ y : Fin T.letters, PIdx Dp (kWord (ι := ι) 1) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') [y]) b c) (Φ.Idx (ofList (someL σ') [y]) b c) ℂ)
  (hQc : ∀ y, LegDecomp C (rq y) (hrq y).mem (Qc y))
  (rqg : ∀ y : Fin T.letters, Mat F.dim (ofList (someL σ') [y]) (.tensor (ofList (someL σ') [y]) (kWord (ι := ι) 1)))
  (hrqg : ∀ y, RReal (rqg y))
  (Qg : ∀ y : Fin T.letters, PIdx Dp (kWord (ι := ι) 1) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') [y]) b c) (Φ.Idx (ofList (someL σ') [y]) b c) ℂ)
  (hQg : ∀ y, LegDecomp C (rqg y) (hrqg y).mem (Qg y)) {O : CodeOps F} (hO : OpsLiteral C O)
  (gC : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (ofList (someL σ') ((withReaders T.signature).output a.1)))
  (hgC : ∀ a, RReal (gC a))
  (rd : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1))))
  (hrd : ∀ a, RReal (rd a))
  (pass : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1)))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) codeLetter))
  (hpass : ∀ a, RReal (pass a)) (hP : ∀ a, Passage C (pass a) (hpass a).mem)
  (hK : ∀ z ∈ K, star z ∈ K)
  (hG : ∀ a b c, EntriesIn K (Φ.map ⟨gC a, (hgC a).mem⟩ b c))
  (hRd : ∀ a i b c, EntriesIn K (codeCompOf C ⟨rd a, (hrd a).mem⟩ b c i))
  (hJ : ∀ (a : RefAtom (withReaders T.signature)) (x : Fin T.letters) (w : List (Fin T.letters)),
    ((x :: w) <:+ (withReaders T.signature).input a.1 ∨ (x :: w) <:+ (withReaders T.signature).output a.1) →
    ∀ b c : J₀, EntriesIn K (Φ.J (ofList (someL σ') [x]) (ofList (someL σ') w) b c))
  (hA : ∀ (a : RefAtom (withReaders T.signature)) (x : Fin T.letters) (w : List (Fin T.letters)),
    ((x :: w) <:+ (withReaders T.signature).input a.1 ∨ (x :: w) <:+ (withReaders T.signature).output a.1) →
    ∀ b c : J₀, EntriesIn K (Φ.map (appInv (F := F) (someL σ') [x] w) b c))

include hK hG hRd hJ hA in
/-- **The family of the configured data of an atom has its entries in `K` at every point of its legs** when the
components of the controlled projectors, the fibres of the generated maps of the coupons, the components of the readers
and, along the suffixes of the words of the atom, the tensor maps and the fibres of the joinings have. -/
theorem cfgKind_Ψ_entriesIn (hQ : ∀ y j b c, EntriesIn K (Qc y j b c)) (a : RefAtom (withReaders T.signature))
    (pts : PIdx Dp (kWord (ι := ι) (cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP a).legs))
    (b c : J₀) :
    EntriesIn K ((cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP a).Ψ pts b c) := by
  revert pts
  unfold cfgKind
  by_cases h₁ : a.1.val < T.signature.coupons
  · rw [dite_eq_left h₁]
    by_cases h₂ : isGuardedRole (roleOf ⟨a.1.val, h₁⟩) = true
    · rw [ite_eq_left h₂]
      intro pts
      refine fvalL_cfgExpr_entriesIn Φ σ' _ _ hK ?_ _ _ (hJ a) (hA a) pts b c
      intro k j b c
      rcases k with ⟨m, y⟩ | u
      exacts [hQ y j b c, hG a b c]
    · rw [ite_eq_right h₂]
      by_cases h₃ : isPlain (roleOf ⟨a.1.val, h₁⟩) = true
      · rw [ite_eq_left h₃]
        intro pts
        refine fvalL_cfgExpr_entriesIn Φ σ' _ _ hK ?_ _ _ (hJ a) (hA a) pts b c
        intro k j b c
        rcases k with ⟨m, y⟩ | u
        exacts [hQ y j b c, hG a b c]
      · rw [ite_eq_right h₃]
        intro _
        exact hG a b c
  · rw [dite_eq_right h₁]
    intro pts
    exact hRd a pts.1 b c

include hK hG hRd hJ hA in
/-- **The family of the configured data with the grade projectors has its entries in `K` at every point of its legs**
(`cfgKind_Ψ_entriesIn` for both kinds of controlled projectors). -/
theorem cfgKindG_Ψ_entriesIn (hQ : ∀ y j b c, EntriesIn K (Qc y j b c))
    (hQ' : ∀ y j b c, EntriesIn K (Qg y j b c)) (a : RefAtom (withReaders T.signature))
    (pts : PIdx Dp (kWord (ι := ι)
      (cfgKindG ρ roleOf Φ C σ' rq hrq Qc hQc rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP a).legs)) (b c : J₀) :
    EntriesIn K
      ((cfgKindG ρ roleOf Φ C σ' rq hrq Qc hQc rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP a).Ψ pts b c) := by
  revert pts
  unfold cfgKindG
  by_cases hg : gradeAtom roleOf a = true
  · rw [ite_eq_left hg]
    exact fun pts => cfgKind_Ψ_entriesIn ρ roleOf Φ C σ' rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP hK hG hRd hJ hA
      hQ' a pts b c
  · rw [ite_eq_right hg]
    exact fun pts => cfgKind_Ψ_entriesIn ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP hK hG hRd hJ hA
      hQ a pts b c

end KindIn

section Zero

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)

/-- The components of the zero map with a code leg vanish. -/
theorem codeCompOf_zero {X Y : Word (Option ι)}
    (h : (0 : Mat F.dim X (.tensor codeLetter Y)) ∈ F.homSpan _ _) (a c : J₀) (i : Fin Dp) :
    codeCompOf C ⟨0, h⟩ a c i = 0 := by
  ext s t
  simp only [codeCompOf, Matrix.of_apply]
  rw [map_eq_zero_of Φ h rfl a c]
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

/-- The fibre of the zero generated map has its entries in `K`. -/
theorem map_zero_entriesIn {K : Subfield ℂ} {X Y : Word (Option ι)} (a c : J₀) :
    EntriesIn K (Φ.map (0 : F.homSpan X Y) a c) := by
  rw [show (0 : F.homSpan X Y) = ⟨0, Submodule.zero_mem _⟩ from rfl, map_eq_zero_of Φ _ rfl]
  exact entriesIn_zero

end Zero

section Phys

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (O : CodeOps F)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := F) (RQ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  (hO : OpsLiteral C O) {K : Subfield ℂ} (hK : ∀ z ∈ K, star z ∈ K)

open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PSig_2

set_option hygiene false in
local notation "KindG" =>
  (fun a => physKindG T R F Φ C O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq hO a)

/-- The fibre of a generated map carried along equalities of its lists has its entries in `K` when the fibre of the
map has. -/
theorem map_listCast_entriesIn {u v u' v' : List (Fin (physTables T R).letters)} (hu : u = u') (hv : v = v')
    (M : Mat F.dim (ofList PL u) (ofList PL v)) (hM : M ∈ F.homSpan _ _)
    (hM' : listCast (X := fun u v => Mat F.dim (ofList PL u) (ofList PL v)) hu hv M ∈ F.homSpan _ _) (b c : J₀)
    (h : EntriesIn K (Φ.map ⟨M, hM⟩ b c)) :
    EntriesIn K (Φ.map ⟨listCast (X := fun u v => Mat F.dim (ofList PL u) (ofList PL v)) hu hv M, hM'⟩ b c) := by
  subst hu hv
  exact h

/-- A family of blocks carried along equalities of its lists has its entries in `K` when the family has. -/
theorem fam_listCast_entriesIn {u v u' v' : List (Fin (physTables T R).letters)} (hu : u = u') (hv : v = v')
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList PL v) b c) (Φ.Idx (ofList PL u) b c) ℂ) (b c : J₀)
    (h : EntriesIn K (M b c)) :
    EntriesIn K (listCast (X := fun u v => ∀ b c : J₀,
      Matrix (Φ.Idx (ofList PL v) b c) (Φ.Idx (ofList PL u) b c) ℂ) hu hv M b c) := by
  subst hu hv
  exact h

/-- **The fibres of the maps of the coupons at the atoms have their entries in `K`** when those of the coupon maps do;
the maps vanish at the coupons of wrong parity and at the readers. -/
theorem physGC_entriesIn (hG : ∀ c h b d, EntriesIn K (Φ.map ⟨gR c h, (hgR c h).mem⟩ b d))
    (a : RefAtom PSig) (b d : J₀) :
    EntriesIn K (Φ.map ⟨physGC T R F gR a, (phys_hg_c T R F gR hgR hzero a).mem⟩ b d) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    by_cases h : RoleParity (physRoleOf T R c)
    · have e := couponAtomMap_coupon (F := F) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR c h r
      have hsub : (⟨physGC T R F gR (Fin.castAdd (physTables T R).letters c, r),
          (phys_hg_c T R F gR hgR hzero (Fin.castAdd (physTables T R).letters c, r)).mem⟩ :
            F.homSpan (ofList PL ((PSig).input (Fin.castAdd (physTables T R).letters c)))
              (ofList PL ((PSig).output (Fin.castAdd (physTables T R).letters c)))) =
          ⟨_, listCast_coupon_mem (physLetterT T R) c _ (hgR c h).mem⟩ := Subtype.ext e
      rw [hsub]
      exact map_listCast_entriesIn T R F Φ _ _ (gR c h) (hgR c h).mem _ b d (hG c h b d)
    · rw [map_eq_zero_of Φ _ (by simp only [physGC, couponAtomMap, Fin.addCases_left]; exact dite_eq_right h) b d]
      exact entriesIn_zero
  | right x =>
    rw [map_eq_zero_of Φ _ (by simp only [physGC, couponAtomMap, Fin.addCases_right]) b d]
    exact entriesIn_zero

/-- **The components of the controlled projectors on the one-letter words have their entries in `K`** when the
components on the letters and the fibres of the unitors of the letters do. -/
theorem physQc_entriesIn (hQ : ∀ x b c i, EntriesIn K (codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c i))
    (hU : ∀ (x : Fin (physTables T R).letters) (b c : J₀),
      EntriesIn K (Φ.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn K (Φ.map ⟨_, mem_unitR' (.letter (PL x))⟩ b c))
    (x : Fin (physTables T R).letters) (j : PIdx Dp (kWord (ι := CompiledLetter Lf.period) 1)) (b c : J₀) :
    EntriesIn K (physQc T R F Φ C RQℓ hRQℓ x j b c) := by
  rw [physQc_eq T R F RQℓ hRQℓ Φ C x j b c]
  exact listEndFib_entriesIn Φ b c (hQ x b c j.1) (hU x b c).1 (hU x b c).2

/-- **The components of the maps with a code leg of the reader atoms have their entries in `K`** when the components of
the readers on the letters and the fibres of the unitors of the letters do; they vanish at the coupons. -/
theorem physReader_entriesIn (hQ : ∀ x b c i, EntriesIn K (codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c i))
    (hU : ∀ (x : Fin (physTables T R).letters) (b c : J₀),
      EntriesIn K (Φ.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn K (Φ.map ⟨_, mem_unitR' (.letter (PL x))⟩ b c))
    (a : RefAtom PSig) (i : Fin Dp) (b c : J₀) :
    EntriesIn K (codeCompOf C ⟨readerAtomMap (physLetterT T R) (fun y => listCodeMap (RQℓ y)) a,
      (rReal_readerAtomMap (physLetterT T R) (fun y => listCodeMap (RQℓ y))
        (fun y => rReal_listCodeMap (hRQℓ y)) hzero a).mem⟩ b c i) := by
  obtain ⟨k, r⟩ := a
  cases k using Fin.addCases with
  | left c' =>
    have h0 : readerAtomMap (physLetterT T R) (fun y => listCodeMap (RQℓ y))
        (Fin.castAdd (physTables T R).letters c', r) = 0 := by
      simp only [readerAtomMap, Fin.addCases_left]
    have hsub : (⟨readerAtomMap (physLetterT T R) (fun y => listCodeMap (RQℓ y))
        (Fin.castAdd (physTables T R).letters c', r),
        (rReal_readerAtomMap (physLetterT T R) (fun y => listCodeMap (RQℓ y))
          (fun y => rReal_listCodeMap (hRQℓ y)) hzero (Fin.castAdd (physTables T R).letters c', r)).mem⟩ :
          F.homSpan (ofList PL ((PSig).input (Fin.castAdd (physTables T R).letters c')))
            (.tensor codeLetter (ofList PL ((PSig).output (Fin.castAdd (physTables T R).letters c'))))) =
        ⟨0, Submodule.zero_mem _⟩ := Subtype.ext h0
    rw [hsub, codeCompOf_zero Φ C]
    exact entriesIn_zero
  | right x =>
    rw [codeCompOf_listCast_fib Φ (physLetterT T R) (withReaders_input_reader _ x).symm
      (withReaders_output_reader _ x).symm (listCodeMap (RQℓ x)) (rReal_listCodeMap (hRQℓ x)).mem
      (fun b c => listEndFib Φ b c (codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c i)) b c i
      (codeCompOf_listCodeMap_fib (hRQℓ x).mem (rReal_listCodeMap (hRQℓ x)).mem b c i) _ _
      (readerAtomMap_reader (physLetterT T R) _ x r)]
    exact fam_listCast_entriesIn T R F Φ _ _ _ b c
      (listEndFib_entriesIn Φ b c (hQ x b c i) (hU x b c).1 (hU x b c).2)

include hK in
/-- **The family of the configured data of an atom of the physical record tables has its entries in `K` at every
point of its legs** (`cfgKindG_Ψ_entriesIn`), with the controlled projectors as readers and grade controlled
projectors, when the components of the controlled projectors, the fibres of the unitors of the letters and of the
coupon maps, and along the suffixes of the words of the atom the tensor maps of a one-letter list with the rest and the
fibres of their joinings have their entries in `K`. -/
theorem physKindG_Ψ_entriesIn (hQl : ∀ x b c i, EntriesIn K (codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c i))
    (hQ : ∀ x b c i, EntriesIn K (codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c i))
    (hU : ∀ (x : Fin (physTables T R).letters) (b c : J₀),
      EntriesIn K (Φ.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn K (Φ.map ⟨_, mem_unitR' (.letter (PL x))⟩ b c))
    (hG : ∀ c h b d, EntriesIn K (Φ.map ⟨gR c h, (hgR c h).mem⟩ b d))
    (hJ : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn K (Φ.J (ofList PL [x]) (ofList PL w) b c))
    (hA : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn K (Φ.map (appInv (F := F) PL [x] w) b c))
    (a : RefAtom PSig)
    (pts : PIdx Dp (kWord (ι := CompiledLetter Lf.period)
      (physKindG T R F Φ C O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq hO a).legs)) (b c : J₀) :
    EntriesIn K ((physKindG T R F Φ C O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq hO a).Ψ pts b c) :=
  cfgKindG_Ψ_entriesIn (physRoles T R) (physRoleOf T R) Φ C (physLetterT T R) (physRq T R F O RQℓ)
    (phys_hrq T R F O RQℓ hRQℓ) (physQc T R F Φ C RQℓ hRQℓ) (phys_h_qc T R F Φ C O RQℓ hRQℓ hO) (physRq T R F O RQℓ)
    (phys_hrq T R F O RQℓ hRQℓ) (physQc T R F Φ C RQℓ hRQℓ) (phys_h_qc T R F Φ C O RQℓ hRQℓ hO) hO (physGC T R F gR)
    (phys_hg_c T R F gR hgR hzero) (readerAtomMap (physLetterT T R) fun y => listCodeMap (RQ y))
    (rReal_readerAtomMap (physLetterT T R) (fun y => listCodeMap (RQ y)) (fun y => rReal_listCodeMap (h_rq y))
      hzero)
    (fun a => passOfList O (physLetterT T R) ((PSig).output a.1)) (fun _ => rReal_passOfList O (physLetterT T R) _)
    (fun _ => passage_passOfList hO (physLetterT T R) _) hK (physGC_entriesIn T R F Φ gR hgR hzero hG)
    (physReader_entriesIn T R F Φ C RQ h_rq hzero hQ hU) hJ hA (physQc_entriesIn T R F Φ C RQℓ hRQℓ hQl hU)
    (physQc_entriesIn T R F Φ C RQℓ hRQℓ hQl hU) a pts b c

variable {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)
  (Pt : ∀ x : Fin (physTables T R).letters, Fin D → Matrix (Fin (pdim Φ PL x)) (Fin (pdim Φ PL x)) ℂ)

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀) => codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c (e v))

include hK O hzero hO in
/-- **Every coefficient of the projected family of an atom lies in `K`** (Lemma 17.26): in Kronecker coordinates at a
pair of outer labels, the family of the atom between the projectors of the tags (`hPj`: the reader projectors of the
controlled projectors are the projectors `Pt` of the tags) is the family of its configured data at the points of the
tags (`phys_h_leg_g`), whose entries lie in `K`, between the Kronecker embeddings, whose entries lie in `K` when the tensor
maps of the letters along the suffixes of the words of the atom have. -/
theorem coef_mem_of_entriesIn
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R F Φ C RQℓ hRQℓ e z = ptAt Φ PL Pt (List.ofFn z))
    (hQl : ∀ x b c i, EntriesIn K (codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c i))
    (hQ : ∀ x b c i, EntriesIn K (codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c i))
    (hU : ∀ (x : Fin (physTables T R).letters) (b c : J₀),
      EntriesIn K (Φ.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn K (Φ.map ⟨_, mem_unitR' (.letter (PL x))⟩ b c))
    (hG : ∀ c h b d, EntriesIn K (Φ.map ⟨gR c h, (hgR c h).mem⟩ b d))
    (hJ : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn K (Φ.J (ofList PL [x]) (ofList PL w) b c))
    (hA : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn K (Φ.map (appInv (F := F) PL [x] w) b c))
    (hJL : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn K (Φ.J (.letter (PL x)) (ofList PL w) b c))
    (a : RefAtom PSig) (z : List (Fin D)) (b c : J₀) (o : WordIdx (pdim Φ PL) ((PSig).output a.1))
    (i : WordIdx (pdim Φ PL) ((PSig).input a.1)) :
    (kronAt Φ PL ((PSig).output a.1) b c *
      cfgFamily (physRoles T R) (physRoleOf T R) Φ PL (fun x t => Pt x (z.getD t 0)) (fun x t => Pt x (z.getD t 0))
        (physFam T R F gR hgR Φ RdF z) a b c * (kronAt Φ PL ((PSig).input a.1) b c)ᴴ) o i ∈ K := by
  have key := phys_h_leg_g T R F Φ C O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RdF RQ h_rq hO e (fun _ _ _ _ => rfl) z.get a
  rw [hPj z.get, List.ofFn_get] at key
  have h2 : EntriesIn K (kronAt Φ PL ((PSig).output a.1) b c *
      (physKindG T R F Φ C O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq hO a).Ψ
        (tagPointAt (CompiledLetter Lf.period) e z.get
          (physKindG T R F Φ C O RQℓ hRQℓ RQℓ hRQℓ gR hgR hzero RQ h_rq hO a).idx) b c *
      (kronAt Φ PL ((PSig).input a.1) b c)ᴴ) :=
    ((kronAt_entriesIn Φ PL hK _ (fun x w h => hJL a x w (Or.inr h)) b c).mul
      (physKindG_Ψ_entriesIn T R F Φ C O RQℓ hRQℓ RQ h_rq gR hgR hzero hO hK hQl hQ hU hG hJ hA a _ b c)).mul
      (EntriesIn.conjTranspose hK (kronAt_entriesIn Φ PL hK _ (fun x w h => hJL a x w (Or.inl h)) b c))
  rw [congrFun (congrFun key b) c] at h2
  exact h2 o i

include hK in
/-- **The coupon matrices of the fibre tables have their entries in `K`** (`recMat`): the coupon maps between the
Kronecker embeddings of their words, scaled by the root scale. -/
theorem recMat_entriesIn (hG : ∀ c h b d, EntriesIn K (Φ.map ⟨gR c h, (hgR c h).mem⟩ b d))
    (hJL : ∀ (k : Fin (physTables T R).signature.coupons) (x : Fin (physTables T R).letters)
      (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (physTables T R).signature.input k ∨ (x :: w) <:+ (physTables T R).signature.output k) →
      ∀ b c : J₀, EntriesIn K (Φ.J (.letter (PL x)) (ofList PL w) b c))
    (k : Fin (physTables T R).signature.coupons) :
    EntriesIn K (recMat Φ (physLetterT T R)
      (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
      (rootScale J₀ (physRoles T R)) k) := by
  unfold recMat
  refine EntriesIn.smul (((kron_entriesIn Φ PL hK _ (fun x w h => hJL k x w (Or.inr h)) _
    (List.suffix_refl _)).mul (entriesIn_blockDiagonal' _ fun p => ?_)).mul (EntriesIn.conjTranspose hK
      (kron_entriesIn Φ PL hK _ (fun x w h => hJL k x w (Or.inl h)) _ (List.suffix_refl _)))) ?_
  · unfold couponGen
    by_cases h : RoleParity (physRoleOf T R k)
    · rw [dite_eq_left h]
      exact hG k h p.1 p.2
    · rw [dite_eq_right h]
      exact map_zero_entriesIn Φ p.1 p.2
  · unfold rootScale
    split_ifs
    · exact inv_mem (natCast_mem K _)
    · exact one_mem K

include hK in
/-- **The tag matrices with the remaining part of a read projection have their entries in `K`** (`recTagA`) when the
components of the controlled projectors and the read projections do. -/
theorem recTagA_entriesIn (hQ : ∀ x b c i, EntriesIn K (codeCompOf C ⟨RQ x, (h_rq x).mem⟩ b c i))
    (PR : ∀ x : Fin (physTables T R).letters, ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (PL x)) b c) (Φ.Idx (.letter (PL x)) b c) ℂ)
    (hPR : ∀ x b c, EntriesIn K (PR x b c)) (t₀ : Fin D) (x : Fin (physTables T R).letters) (t : Fin D) :
    EntriesIn K (recTagA Φ (physLetterT T R) RdF PR t₀ x t) := by
  unfold recTagA
  rw [recTag_eq]
  refine entriesIn_sum _ _ fun b _ => entriesIn_sum _ _ fun c _ =>
    ((letterCol_entriesIn Φ PL x b c).mul ((hQ x b c (e t)).add ?_)).mul
      (EntriesIn.conjTranspose hK (letterCol_entriesIn Φ PL x b c))
  split_ifs
  · intro i j
    rw [Matrix.sub_apply]
    exact sub_mem (entriesIn_one i j) (hPR x b c i j)
  · exact entriesIn_zero

end Phys

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
