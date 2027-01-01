module

public import SymPlGH.Paper.Section17EntriesData
public import SymPlGH.Paper.Section17SlotFormRoles

/-!
# Lemma 17.27 for the averaged record evaluation

The data of the proof of Lemma 17.27 (`EntriesInternals`) for the face entries of the averaged typed record
evaluation of the compiled expression (`faceEntriesAvg`), with the labelled strand data of its atoms
(`entriesInternalsAvg`): the closed program of the diagram is the printed template at the face label, run on arcs by
`strandValueProgram`; the slots are the strands of the graded frames, isometries on the coordinates at their labels
(`grFrame_conj_mul`); the arrays are the fibre blocks of the labelled frames of the atoms, and the program of an atom is
its strand program at its left face label (`atomMovesP`), with kernels in the slot tables at the face labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

theorem KernelIn.mono {K : Type} {d : ℕ} {S S' : Set (Matrix (Fin d) (Fin d) K)} (h : S ⊆ S') :
    ∀ {μ : Move K d}, KernelIn S μ → KernelIn S' μ
  | .mat _ _, hμ => h hμ
  | .cup _ _, hμ => h hμ
  | .cap _ _, hμ => h hμ
  | .cross _, _ => trivial

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q} {L : ExactFieldPresentation} (ι' : P.field.K →ₐ[ℚ] L.K)
  {Tb : TypedRecordTables L} [NeZero Tb.letters] {N : ℕ} [NeZero N] {W : Type} (ρ : CompiledRoles Tb N W)
  (hN : 0 < N) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (scalar : NonemptyConnectedPublicGraphInput → L.K)
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  (scalarP : Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits
    L.toValueCodecPresentation.bitEncoding)
  (hscalar : ∀ G, scalarP.run G = scalar G)
  (D : ℕ) [NeZero D]
  -- the labelled strand data
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → Gl)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (frL : Slot N Tb.letters Tb.signature.coupons → Fin D → Fin D → Fin D → J₀ →
      Matrix (Fin n) (Fin n) L.K)
  (frRL : Slot N Tb.letters Tb.signature.coupons → Fin D → Gl → J₀ → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N Tb.letters Tb.signature.coupons → Config D → J₀ → ZMod 2)
  (plainML : Slot N Tb.letters Tb.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) L.K) (σc : L.K →+* L.K)
  (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config D) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N Tb.letters Tb.signature.coupons) (τ : Config D) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))
  (hσ : ∀ x, σc (σc x) = x) (hκ : ∀ x, L.complexEmbedding (σc x) = star (L.complexEmbedding x))
  -- the fibre, its code, the loop average, the graded frames, the pure cups and the frames of the atoms
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin Tb.letters → ι) (e : Fin D ≃ Fin Dp) {O : CodeOps F} (hO : OpsLiteral C O)
  (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
  (x₀ : J₀) (hL : LoopAverage C x₀)
  (Fr : GradedFramesOn Φ (someL σ') Gl n (sOf ρ))
  (hspDual : ∀ x (m l : J₀) (h : Gl) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin n), Fr.sp (ρ.letter x) m l h ι' →
    Fr.sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x))
  (LB : LetterBends ρ F σ')
  (hform : PureCupFormL ρ Φ σ' LB (P := L.toMatrixValuePresentation D) L.complexEmbedding (sOf ρ) (sOf_dualL ρ) crd Fr)
  (Fc : ∀ G, AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) L.complexEmbedding e (sOf ρ) σc
    {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
    (tagCount (compiledExprOf ρ hN collect (code G)))
    (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
    (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B))
  -- the tables of values on the signature of `Tb`, the value identity, and the record the average of the entries over
  -- the exterior labels
  (dimV : Fin Tb.letters → ℕ)
  (matV : ∀ k, Matrix (WordIdx dimV (Tb.signature.output k)) (WordIdx dimV (Tb.signature.input k)) L.K)
  (rdV : Fin Tb.letters → ℕ) (tagV : ∀ a, Fin (rdV a) → Matrix (Fin (dimV a)) (Fin (dimV a)) L.K)
  (completeV : ∀ a, ∑ i, tagV a i = 1)
  (hval : ∀ G, ι' (value P G.val.val) = scalar G *
    (Tb.withData dimV matV rdV tagV completeV).value (compiledExprOf ρ hN collect (code G) : Expr Tb.signature [] []))
  (hr : ∀ a, rdV a ≤ D)
  (h10 : ∀ G (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D),
    (Tb.withData dimV matV rdV tagV completeV).tupleRecord (d := D)
        (compiledExprOf ρ hN collect (code G) : Expr Tb.signature [] []) z =
      (Fintype.card J₀ : L.K)⁻¹ *
        ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x)

/-- The slot tables at the face labels: the kernels of the strand programs of the atoms. -/
def atomTab : Set (Matrix (Fin sd) (Fin sd) L.K) :=
  Set.range fun p : J₀ × Fin (closedSlotLetters N Tb D) =>
    strandTabC crd (xTrs tagTr lineR trXL p.1) (frAt frL p.1) (frRAt frRL p.1) (frShAt frSh p.1)
      (plainAt plainML p.1) σc p.2

theorem kernelIn_localMove (l : J₀) {R : ℕ} (tab : Fin R → Config D → Fin (closedSlotLetters N Tb D) × ZMod 2)
    (τ : Config D) (e : LocalEntry (closedSlotLetters N Tb D) R) :
    KernelIn (atomTab D tagTr lineR trXL crd frL frRL frSh plainML σc)
      (localMove (strandTabC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l)
        (plainAt plainML l) σc) tab τ e).1 := by
  refine KernelIn.mono ?_ (kernelIn_toMove _ _)
  rintro A ⟨j, rfl⟩
  exact ⟨(l, j), rfl⟩

/-- **The kernels of the strand program of an atom lie in the slot tables at the face labels.** -/
theorem atomMovesP_tab {kt : ℕ} (t : Fin kt → Fin D) (l : J₀) (a : RefAtom (withReaders Tb.signature)) :
    ∀ μ ∈ atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a,
      KernelIn (atomTab D tagTr lineR trXL crd frL frRL frSh plainML σc) μ := by
  obtain ⟨c, r⟩ := a
  induction c using Fin.addCases with
  | left c =>
    intro μ hμ
    simp only [atomMovesP, Fin.addCases_left, List.mem_map] at hμ
    obtain ⟨e, -, rfl⟩ := hμ
    exact kernelIn_localMove D tagTr lineR trXL crd frL frRL frSh plainML σc _ _ _ _
  | right x =>
    intro μ hμ
    simp only [atomMovesP, Fin.addCases_right, List.mem_map] at hμ
    obtain ⟨e, -, rfl⟩ := hμ
    exact kernelIn_localMove D tagTr lineR trXL crd frL frRL frSh plainML σc _ _ _ _

/-- **A local entry moves with its kind and on its slot whatever the tables.** -/
theorem sameSlot_localMove {m R : ℕ} {K K' : Type} [CommRing K] [CommRing K'] {d d' : ℕ}
    (Tab : Fin m → Matrix (Fin d) (Fin d) K) (tab : Fin R → Config D → Fin m × ZMod 2)
    (Tab' : Fin m → Matrix (Fin d') (Fin d') K') (tab' : Fin R → Config D → Fin m × ZMod 2) (τ τ' : Config D)
    (e : LocalEntry m R) : SameSlot (localMove Tab tab τ e).1 (localMove Tab' tab' τ' e).1 := by
  obtain ⟨⟨k, p, a, z⟩, b, κ⟩ := e
  fin_cases k <;> cases b <;>
    simp [localMove, instLocal, codeMove, MoveCode.decode, SMove.toMove, SameSlot]

include hcov in
/-- **The strand program of an atom acts on the slots of its input and ends on those of its output.** -/
theorem atomMovesP_range {kt : ℕ} (t : Fin kt → Fin D) (l : J₀) (a : RefAtom (withReaders Tb.signature)) :
    InRange (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a)
        (strandLen (sOf ρ) ((withReaders Tb.signature).input a.1)) ∧
      widthOut (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a)
        (strandLen (sOf ρ) ((withReaders Tb.signature).input a.1)) =
          strandLen (sOf ρ) ((withReaders Tb.signature).output a.1) := by
  obtain ⟨c, r⟩ := a
  induction c using Fin.addCases with
  | left c' =>
    have hsh := couponShape_closedP ρ roleOf crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l)
      (frShAt frSh l) (plainAt plainML l) σc hcov c' (refConfig (List.ofFn t, List.ofFn t) r)
    have hF : List.Forall₂ SameSlot
        (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l ⟨Fin.castAdd Tb.letters c', r⟩)
        ((couponLCP ρ roleOf (d := D) c').map fun e =>
          (localMove (strandTabC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l)
            (plainAt plainML l) σc) (strandTabOfC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l)
              (frShAt frSh l) (plainAt plainML l) σc) (refConfig (List.ofFn t, List.ofFn t) r) e).1) := by
      simp only [atomMovesP, Fin.addCases_left, couponLCP, couponLSP, List.map_map]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun e _ => sameSlot_localMove D _ _ _ _ _ _ _
    obtain ⟨h1, h2⟩ := inRange_widthOut_of_sameSlot _ _ hF (strandLen (sOf ρ) (Tb.signature.input c'))
    show InRange _ (strandLen (sOf ρ) ((withReaders Tb.signature).input (Fin.castAdd Tb.letters c'))) ∧ _
    rw [withReaders_input_coupon, withReaders_output_coupon]
    exact ⟨h1.2 hsh.1, h2.trans hsh.2⟩
  | right x =>
    have hsh := readerShape_closed ρ crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l)
      (plainAt plainML l) σc (D := D) x (refConfig (List.ofFn t, List.ofFn t) r)
    have hlen : strandLen (sOf ρ) [x] = sOf ρ x := by simp [strandLen]
    show InRange _ (strandLen (sOf ρ) ((withReaders Tb.signature).input (Fin.natAdd Tb.signature.coupons x))) ∧ _
    rw [withReaders_input_reader, withReaders_output_reader, hlen]
    simp only [atomMovesP, Fin.addCases_right]
    exact hsh

/-- A label path fits a coordinate tuple exactly when the labels of its coordinates fit. -/
theorem labelsFit_iff_fits {L' : Type} {F' : Alphabet L'} {line' neutral' evenSort' : L' → Prop}
    {reader' : ∀ W : Word L', Set (Mat F'.dim W W)} (Φ' : LabelledSuperFibre F' J₀ line' neutral' evenSort' reader')
    {n' : ℕ} (σ'' : Fin n' → L') :
    ∀ (w : List (Fin n')) (p : Path J₀ w) (s : WordIdx (pdim Φ' σ'') w),
      LabelsFit Φ' σ'' w p s ↔ Fits₀Of (coordLabels Φ' σ'') w p s
  | [], _, _ => Iff.rfl
  | x :: w, p, s => by
    simp only [LabelsFit, Fits₀Of]
    exact and_congr Iff.rfl (labelsFit_iff_fits Φ' σ'' w _ s.2)

/-- The bound on the number of moves of the strand programs of the atoms. -/
def progBoundAvg : ℕ :=
  (Finset.univ.sup fun c : Fin Tb.signature.coupons => (couponLSPT ρ roleOf (d := D) c).length) +
    Finset.univ.sup fun x : Fin Tb.letters => (readerLC ρ (D := D) x).length

theorem atomMovesP_length {kt : ℕ} (t : Fin kt → Fin D) (l : J₀) (a : RefAtom (withReaders Tb.signature)) :
    (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a).length ≤ progBoundAvg ρ D roleOf := by
  obtain ⟨c, r⟩ := a
  induction c using Fin.addCases with
  | left c' =>
    simp only [atomMovesP, Fin.addCases_left, List.length_map]
    exact (Finset.le_sup (f := fun c : Fin Tb.signature.coupons => (couponLSPT ρ roleOf (d := D) c).length)
      (Finset.mem_univ c')).trans (Nat.le_add_right _ _)
  | right x =>
    simp only [atomMovesP, Fin.addCases_right, List.length_map]
    exact (Finset.le_sup (f := fun x : Fin Tb.letters => (readerLC ρ (D := D) x).length)
      (Finset.mem_univ x)).trans (Nat.le_add_left _ _)

/-- The bound on the number of slots of the words of the atoms. -/
def slotBoundAvg : ℕ :=
  Finset.univ.sup fun c : Fin (withReaders Tb.signature).coupons =>
    strandLen (sOf ρ) ((withReaders Tb.signature).input c) + strandLen (sOf ρ) ((withReaders Tb.signature).output c)

theorem slots_le_avg (a : RefAtom (withReaders Tb.signature)) :
    strandLen (sOf ρ) ((withReaders Tb.signature).input a.1) ≤ slotBoundAvg ρ ∧
      strandLen (sOf ρ) ((withReaders Tb.signature).output a.1) ≤ slotBoundAvg ρ := by
  have h := Finset.le_sup (f := fun c : Fin (withReaders Tb.signature).coupons =>
    strandLen (sOf ρ) ((withReaders Tb.signature).input c) + strandLen (sOf ρ) ((withReaders Tb.signature).output c))
    (Finset.mem_univ a.1)
  exact ⟨(Nat.le_add_right _ _).trans h, (Nat.le_add_left _ _).trans h⟩

/-- The compiled expression of an input with its references, the expression of the face entries. -/
abbrev pexprAvg (G : NonemptyConnectedPublicGraphInput) :
    PExpr (RefAtom (withReaders Tb.signature)) (fun a => (withReaders Tb.signature).input a.1)
      (fun a => (withReaders Tb.signature).output a.1) [] [] :=
  compiledRefExpr ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))

/-- The strand matrix of an atom where the labels pass it. -/
theorem compiledMLP_eq_of {kt : ℕ} (t : Fin kt → Fin D) (a : RefAtom (withReaders Tb.signature))
    (p : Path J₀ ((withReaders Tb.signature).input a.1)) (q : Path J₀ ((withReaders Tb.signature).output a.1)) :
    compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q =
      Matrix.of fun y x => if fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q then
        kern par (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t (p 0) a)
          (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) else 0 := by
  classical
  ext y x
  by_cases h : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q
  · rw [compiledMLP_of_law ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a h]
    simp only [Matrix.of_apply, h, ↓reduceIte]
    rfl
  · rw [compiledMLP_of_not ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a h]
    simp only [Matrix.of_apply, h, ↓reduceIte]
    rfl

include hcollect hcode in
/-- **Every array of an atom of the compiled expression is the kernel of its strand program, read through the
frames.** -/
theorem atomArrays_avg (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
    (a : RefAtom (withReaders Tb.signature)) (ha : a ∈ PExpr.atoms (pexprAvg ρ hN collect code G))
    (p : Path J₀ ((withReaders Tb.signature).input a.1)) (q : Path J₀ ((withReaders Tb.signature).output a.1))
    (hpq : EndsAgree p q) :
    (Matrix.of fun y x => if fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn z, List.ofFn z) a p = some q then
        kern par (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc z (p 0) a)
          (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) else 0).map L.complexEmbedding *
        wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders Tb.signature).input a.1) p =
      wordFrame (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) ((withReaders Tb.signature).output a.1) q *
        fibreBlkΨ Φ (someL σ') (fun a => (Fc G).Ψ a (tagPointAt ι e z ((Fc G).idx a))) a p q := by
  have hfit := compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  have hS : a ∈ {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))} := by
    show a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))
    rw [← atoms_compiledRefExpr ρ (stdConfig ρ.words) _ hfit]
    exact ha
  rw [← compiledMLP_eq_of]
  exact (Fc G).rel z a hS p q hpq

include hcollect hcode hgroups hcov hpar hfrL hfrRL hplainL in
/-- **The closed strand program printed at a face label acts on the empty row and ends on it, by homogeneous
moves.** -/
theorem closedMoves_valid (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (b : J₀) :
    let ms := ((((compiledTemplateP ρ roleCode groupsP D roleOf (nJ := nJ)).run G).map
      (instantiateRefL (tabOfProgramAt (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (eJ b)) (List.ofFn z, List.ofFn z))).map MoveCode.decode).map
          fun μ => μ.1.toMove (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
    InRange ms 0 ∧ widthOut ms 0 = 0 ∧ ∀ μ ∈ ms, ∃ sh, MoveHomog par (μ, sh) := by
  intro ms
  have hfit := compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  have hms : ms = ((((compiledTemplateSL ρ (stdConfig ρ.words) (sOf ρ) (couponLLc ρ roleOf (d := D) (nJ := nJ))
      (readerLLc ρ roleOf (d := D) (nJ := nJ)) (compiledGroupsOf hN ρ.words collect (code G))).map
      (instantiateRefL (tabLabc ρ roleOf tagTr lineR trXL eJ b crd frL frRL frSh plainML σc)
        (List.ofFn z, List.ofFn z))).map MoveCode.decode).map
          fun μ => μ.1.toMove (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)) := by
    simp only [ms]
    rw [Program.comp_run, hgroups, compiledTemplateSLProgram_run]
    erw [tabOfProgramAt_tabLabc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc b]
  rw [hms, ← template_compiledRefExprL ρ (stdConfig ρ.words) (sOf ρ) (couponLLc ρ roleOf (d := D) (nJ := nJ))
    (readerLLc ρ roleOf (d := D) (nJ := nJ)) _ hfit]
  set E := compiledRefExprL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))
  have e : ((((RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := D) (nJ := nJ)) E).map
      (instantiateRefL (tabLabc ρ roleOf tagTr lineR trXL eJ b crd frL frRL frSh plainML σc)
        (List.ofFn z, List.ofFn z))).map MoveCode.decode).map
      fun μ => μ.1.toMove (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)) =
      (RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := D) (nJ := nJ)) E).map
        (refMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
          (tabLabc ρ roleOf tagTr lineR trXL eJ b crd frL frRL frSh plainML σc) (List.ofFn z, List.ofFn z)) := by
    simp only [List.map_map]; rfl
  have hf := template_map_refMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (sOf ρ)
    (progsLc ρ roleOf (d := D) (nJ := nJ)) (tabLabc ρ roleOf tagTr lineR trXL eJ b crd frL frRL frSh plainML σc)
    (List.ofFn z, List.ofFn z) E
  obtain ⟨h1, h2, -⟩ := PExpr.flatten_spec par (atomFormL_of_ribbonFormAtL
    (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (sOf ρ) (progsLc ρ roleOf (d := D) (nJ := nJ))
    (tabLabc ρ roleOf tagTr lineR trXL eJ b crd frL frRL frSh plainML σc) par
    (matAtLc ρ roleOf tagTr lineR trXL eJ b crd frL frRL frSh plainML σc par)
    (ribbonFormAtL_cells ρ roleOf tagTr lineR trXL eJ b crd frL frRL frSh plainML σc par hcov)
    (List.ofFn z, List.ofFn z)) E
  have hH' := homogAllL_template (sOf ρ) (progsLc ρ roleOf (d := D) (nJ := nJ)) L par
    (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
    (tabLabc ρ roleOf tagTr lineR trXL eJ b crd frL frRL frSh plainML σc)
    (progsLc_homog ρ roleOf tagTr lineR trXL eJ b crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL) E
  change InRange _ 0 ∧ widthOut _ 0 = 0 ∧ _
  refine ⟨by rw [e, hf]; exact h1, by rw [e, hf]; exact h2, fun μ hμ => ?_⟩
  simp only [List.map_map, List.mem_map] at hμ
  obtain ⟨e', he', rfl⟩ := hμ
  exact ⟨_, hH' e' he' (List.ofFn z, List.ofFn z)⟩

include hcollect hcode hval hgroups hscalar hr hcov hinj hpar hfrL hfrRL hplainL hσ hκ hspDual hform Fc hL h10 in
/-- **The data of Lemma 17.27 for the averaged record evaluation**: for blocks whose labelled evaluation at every
face label is the entry there (`hlab`), the face entries `faceEntriesAvg` carry the closed program of the printed
template, run on arcs, the graded frames, the fibre blocks of the labelled frames of the atoms and the strand programs
of the atoms. -/
def entriesInternalsAvg
    (blk : ∀ G, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) →
      ∀ a : RefAtom (withReaders Tb.signature), Path J₀ ((withReaders Tb.signature).input a.1) →
        Path J₀ ((withReaders Tb.signature).output a.1) →
        Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders Tb.signature).output a.1))
          (WordIdx (pdim Φ (someL σ')) ((withReaders Tb.signature).input a.1)) ℂ)
    (hlab : ∀ G z x, L.complexEmbedding
        (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) =
      lvalB (blk G z) (pexprAvg ρ hN collect code G) (atLabel x, ()) (atLabel x, ())) :
    EntriesInternals (faceEntriesAvg ι' ρ hN roleCode collect hcollect code hcode scalar groupsP hgroups scalarP hscalar
      D roleOf hcov hinj tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL hσ hκ Φ C σ'
      e hO finite x₀ hL Fr hspDual LB hform Fc dimV matV rdV tagV completeV hval hr h10 (pexprAvg ρ hN collect code)
      blk hlab) where
  sd := sd
  par := par
  mT := lettersOfL 2 (closedSlots N Tb) D nJ
  tab := TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc
  codes G z b := ((compiledTemplateP ρ roleCode groupsP D roleOf (nJ := nJ)).run G).map
    (instantiateRefL (tabOfProgramAt (tabLabcProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
      (eJ b)) (List.ofFn z, List.ofFn z))
  arcs G z b := (faceEntryAvg_run ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov tagTr lineR
      trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z b).trans
    (strandValue_compiledTemplateP ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov tagTr lineR
      trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z b).symm
  closed G z b := by
    refine (faceEntryAvg_run ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov tagTr lineR
      trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z b).trans ?_
    show refTemplateValueL _ _ par _ _ = _
    rw [Program.comp_run, hgroups, compiledTemplateSLProgram_run]
    erw [tabOfProgramAt_tabLabc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc (b : J₀)]
    simp only [refTemplateValueL, List.map_map]
    rfl
  closed_range G z b := (closedMoves_valid ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov tagTr
    lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z b).1
  closed_width G z b := (closedMoves_valid ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov tagTr
    lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z b).2.1
  closed_homog G z b := (closedMoves_valid ρ hN roleCode collect hcollect code hcode groupsP hgroups D roleOf hcov tagTr
    lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z b).2.2
  s := sOf ρ
  lab := coordLabels Φ (someL σ')
  W := grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B
  W_isom x l l' := grFrame_conj_mul Φ (someL σ') crd (sOf ρ) Fr x l l'
  W_lab _ _ _ _ _ h := grFrame_labels Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B h
  Ψ G z := fibreBlkΨ Φ (someL σ') fun a => (Fc G).Ψ a (tagPointAt ι e z ((Fc G).idx a))
  face_Ψ G z b := by
    refine ((FaceEntries.faceProgram_run _ G z b).symm.trans ?_)
    refine (congrArg L.complexEmbedding (faceEntryAvg_run ρ hN roleCode collect hcollect code hcode groupsP hgroups D
      roleOf hcov tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL G z b)).trans ?_
    exact entryAt_eq_lvalB_relL ρ hN collect hcollect code hcode D roleOf hcov hinj tagTr lineR trXL eJ crd frL frRL
      frSh plainML σc par Φ C σ' e (fun _ => grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B)
      (fun G => (Fc G).toAtomRelL) G z b
  Ψ_fit G z a p q j i h := by
    have h' := h
    simp only [fibreBlkΨ] at h'
    split_ifs at h' with hf
    · exact ⟨labelsFit_iff_fits Φ (someL σ') _ q j |>.1 hf.1, labelsFit_iff_fits Φ (someL σ') _ p i |>.1 hf.2⟩
    · exact absurd rfl h'
  tabA := atomTab D tagTr lineR trXL crd frL frRL frSh plainML σc
  tabA_finite := Set.finite_range _
  prog G z a l := atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc z l a
  prog_tab G z a l := atomMovesP_tab ρ D roleOf tagTr lineR trXL crd frL frRL frSh plainML σc z l a
  prog_range G z a l := (atomMovesP_range ρ D roleOf hcov tagTr lineR trXL crd frL frRL frSh plainML σc z l a).1
  prog_width G z a l := (atomMovesP_range ρ D roleOf hcov tagTr lineR trXL crd frL frRL frSh plainML σc z l a).2
  prog_homog G z a l := Section17Slots.atomMovesP_homog (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR)
    (trXL := trXL) (crd := crd) (frL := frL) (frRL := frRL) (frSh := frSh) (plainML := plainML) (σc := σc) (par := par)
    (parI := parI) (hpar := hpar) (hfrL := hfrL) (hfrRL := hfrRL) (hplainL := hplainL) z l a
  prog_caps G z a l := Section17Slots.atomMovesP_capsFirst ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc z l a
  progBound := progBoundAvg ρ D roleOf
  prog_length G z a l := atomMovesP_length ρ D roleOf tagTr lineR trXL crd frL frRL frSh plainML σc z l a
  slotBound := slotBoundAvg ρ
  slots_le a := slots_le_avg ρ a
  law G z a := fibreLawP (J₀ := J₀) lineR (tagSteps tagTr) ρ roleOf (List.ofFn z, List.ofFn z) a
  arrays G z a ha p q hpq := atomArrays_avg ρ hN collect hcollect code hcode D roleOf tagTr lineR trXL crd frL frRL
    frSh plainML σc par Φ C σ' e Fr Fc G z a ha p q hpq

end SymPlGH.Paper.Section17
