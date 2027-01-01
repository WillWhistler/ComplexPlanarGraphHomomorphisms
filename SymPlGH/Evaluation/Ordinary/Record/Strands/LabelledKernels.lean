module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCells
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPaths

/-!
# The kernels of the labelled template of the compiled expression

See Lemma 17.27. The programs of the coupons read at their tags have the strand widths of their
words (`couponShape_closedP`), and so do their keyed programs over the labelled letters, whose moves have the kinds and
slots of the moves of the closed programs (`ribbonFormAtL_cells`). The labelled template therefore reads every labelled
atom as the kernel of its keyed program at its labelled configuration (`matAtLc`).

Where the check of the law passes at the labels of an atom, its keyed program moves as the program of its role read at
its tags with every letter at the label of its face (`progAtL_coupon_pass`, `progAtL_reader_pass`), so its matrix is the
strand matrix of the atom at the label of its left face (`atomMatL_pass`); where the check fails its matrix is zero
(`atomMatL_fail`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## The strand widths of the coupon programs read at their tags -/

section Shapes

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {D : ℕ} [NeZero D]
  (trs : SlotKey N → Config D → G × G × G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σ : Lp.K →+* Lp.K)
  (hcov : ∀ c, ρ.coupon (roleOf c) = c)

include hcov in
/-- **The coupon programs read at their tags have the widths of their words.** -/
theorem couponShape_strandsP :
    CouponShape (sOf ρ) (couponLSP ρ roleOf (d := D)) (strandTab crd trs fr frR frSh plainM)
      (strandTabOf crd trs fr frR frSh plainM) := by
  intro c τ
  have hin : T.signature.input c = (roleOf c).input.map ρ.letter := by rw [← ρ.input_eq, hcov]
  have hout : T.signature.output c = ((roleOf c).output ρ.words).map ρ.letter := by rw [← ρ.output_eq, hcov]
  rw [hin, hout, strandLen_letters, strandLen_letters]
  exact roleProgP_range ρ.letter ρ.words (fun w => ρ.coupon (.block w)) crd trs fr frR frSh plainM (roleOf c) τ

include hcov in
/-- **The coupon programs read at their tags over the closed tables have the widths of their words.** -/
theorem couponShape_closedP :
    CouponShape (sOf ρ) (couponLCP ρ roleOf (d := D)) (strandTabC crd trs fr frR frSh plainM σ)
      (strandTabOfC crd trs fr frR frSh plainM σ) :=
  couponShape_mapEntry closeLetter (closedKind false false) _ _ _ _
    (strandTabC_close crd trs fr frR frSh plainM σ)
      (strandTabOfC_close crd trs fr frR frSh plainM σ)
    (sOf ρ) _ (couponShape_strandsP ρ roleOf crd trs fr frR frSh plainM hcov)

end Shapes

/-- Lists mapped by a function of the position and by a function of the entry alone are related entrywise. -/
theorem forall₂_mapIdx_map {α β γ : Type} (R : β → γ → Prop) :
    ∀ (l : List α) (f : ℕ → α → β) (g : α → γ), (∀ i a, R (f i a) (g a)) → List.Forall₂ R (l.mapIdx f) (l.map g)
  | [], _, _, _ => by simp
  | a :: l, f, g, h => by
    rw [List.mapIdx_cons, List.map_cons]
    exact .cons (h 0 a) (forall₂_mapIdx_map R l _ g fun i a => h (i + 1) a)

/-! ## The kernels -/

section Kernels

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The programs of the coupons and the readers over the labelled letters.** -/
abbrev progsLc : Fin (withReaders T.signature).coupons →
    List (LocalEntry (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))) :=
  couponsWithReaders (couponLLc ρ roleOf (d := d) (nJ := nJ)) (readerLLc ρ roleOf (d := d) (nJ := nJ))

/-- **The matrices of the labelled template**: the kernels of the keyed programs at a labelled configuration. -/
def matAtLc (τL : ConfigL d (1 + 2 * N)) (c : Fin (withReaders T.signature).coupons) :
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output c))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input c)) Lp.K :=
  fun y x => kern par ((progAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
    (progsLc ρ roleOf (d := d) (nJ := nJ)) (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c
    τL).map Prod.fst)
    (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)

/-- The labelled program of a coupon at a configuration. -/
theorem progAtL_coupon (c' : Fin T.signature.coupons) (τL : ConfigL d (1 + 2 * N)) :
    progAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (progsLc ρ roleOf (d := d) (nJ := nJ))
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) (Fin.castAdd T.letters c') τL =
      (couponLLc ρ roleOf (d := d) (nJ := nJ) c').map (localMoveL
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) (Fin.castAdd T.letters c') τL) := by
  simp only [progAtL, progsLc, couponsWithReaders, Fin.addCases_left]

/-- The labelled program of a reader at a configuration. -/
theorem progAtL_reader (x : Fin T.letters) (τL : ConfigL d (1 + 2 * N)) :
    progAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (progsLc ρ roleOf (d := d) (nJ := nJ))
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) (Fin.natAdd T.signature.coupons x) τL =
      (readerLLc ρ roleOf (d := d) (nJ := nJ) x).map (localMoveL
        (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) (Fin.natAdd T.signature.coupons
            x) τL) := by
  simp only [progAtL, progsLc, couponsWithReaders, Fin.addCases_right]

/-- **A keyed entry moves with the kind and on the slot of the entry.** -/
theorem sameSlot_keyE {m R : ℕ} (Tab' : Fin m → Matrix (Fin sd) (Fin sd) Lp.K) (tab' : Fin R → Config d → Fin m × ZMod 2)
    (c : Fin (withReaders T.signature).coupons) (τL : ConfigL d (1 + 2 * N)) (τ : Config d) (i : ℕ)
    (e : LocalEntry (closedSlotLetters N T d) (closedSlots N T)) (e' : LocalEntry m R) (h : e'.1.1 = e.1.1)
    (h' : e'.1.2.1 = e.1.2.1) :
    SameSlot (localMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL
        (keyE ρ roleOf i (mapEntry (toLetterL (N := N) (T := T) (d := d) (nJ := nJ)) id e))).1
      (localMove Tab' tab' τ e').1 := by
  obtain ⟨⟨k, p, a, z⟩, b, κ⟩ := e
  obtain ⟨⟨k', p', a', z'⟩, b', κ'⟩ := e'
  simp only at h h'
  rw [h, h']
  fin_cases k <;> cases b <;> cases b' <;>
    simp [localMoveL, instLocalL, localMove, instLocal, codeMove, MoveCode.decode, keyE, mapEntry, SMove.toMove,
      SameSlot]

variable (hcov : ∀ c, ρ.coupon (roleOf c) = c)

include hcov in
/-- **The keyed programs over the labelled letters have the strand widths of their words**, so the labelled template
reads every labelled atom as the kernel of its keyed program. -/
theorem ribbonFormAtL_cells :
    RibbonFormAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (sOf ρ)
      (progsLc ρ roleOf (d := d) (nJ := nJ))
      (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) par
      (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par) := by
  intro τL
  have key : ∀ c : Fin (withReaders T.signature).coupons,
      InRange ((progAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (progsLc ρ roleOf (d := d) (nJ := nJ))
          (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL).map Prod.fst)
        (strandLen (sOf ρ) ((withReaders T.signature).input c)) ∧
      widthOut ((progAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (progsLc ρ roleOf (d := d) (nJ := nJ))
          (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL).map Prod.fst)
        (strandLen (sOf ρ) ((withReaders T.signature).input c)) =
        strandLen (sOf ρ) ((withReaders T.signature).output c) := by
    intro c
    induction c using Fin.addCases with
    | left c' =>
      have hsh := couponShape_closedP ρ roleOf crd (xTrs tagTr lineR trXL x₀) (frAt frL x₀) (frRAt frRL x₀) (frShAt
          frSh x₀)
        (plainAt plainML x₀) σc hcov c' τL.1
      have hF : List.Forall₂ SameSlot
          ((progAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (progsLc ρ roleOf (d := d) (nJ := nJ))
            (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) (Fin.castAdd T.letters c') τL).map
              Prod.fst)
          ((couponLCP ρ roleOf (d := d) c').map fun e =>
            (localMove (strandTabC crd (xTrs tagTr lineR trXL x₀) (frAt frL x₀) (frRAt frRL x₀) (frShAt frSh x₀)
              (plainAt plainML x₀) σc) (strandTabOfC crd (xTrs tagTr lineR trXL x₀) (frAt frL x₀) (frRAt frRL x₀)
                  (frShAt frSh x₀)
              (plainAt plainML x₀) σc) τL.1
                e).1) := by
        rw [progAtL_coupon, List.map_map, couponLLc, List.forall₂_map_left_iff]
        exact forall₂_mapIdx_map _ _ _ _ fun i e =>
          sameSlot_keyE ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc _ _ _ _ _ i e e rfl rfl
      obtain ⟨h1, h2⟩ := inRange_widthOut_of_sameSlot _ _ hF (strandLen (sOf ρ) (T.signature.input c'))
      rw [withReaders_input_coupon, withReaders_output_coupon]
      exact ⟨h1.2 hsh.1, h2.trans hsh.2⟩
    | right x =>
      have hsh := readerShape_closed ρ crd (xTrs tagTr lineR trXL x₀) (frAt frL x₀) (frRAt frRL x₀) (frShAt frSh x₀)
        (plainAt plainML x₀) σc
        (D := d) x τL.1
      have hF : List.Forall₂ SameSlot
          ((progAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (progsLc ρ roleOf (d := d) (nJ := nJ))
            (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) (Fin.natAdd T.signature.coupons x)
              τL).map Prod.fst)
          ((readerLC ρ (D := d) x).map fun e =>
            (localMove (strandTabC crd (xTrs tagTr lineR trXL x₀) (frAt frL x₀) (frRAt frRL x₀) (frShAt frSh x₀)
              (plainAt plainML x₀) σc) (strandTabOfC crd (xTrs tagTr lineR trXL x₀) (frAt frL x₀) (frRAt frRL x₀)
                  (frShAt frSh x₀)
              (plainAt plainML x₀) σc) τL.1
                e).1) := by
        rw [progAtL_reader, List.map_map, readerLLc, List.map_map, List.forall₂_map_left_iff,
          List.forall₂_map_right_iff]
        exact List.forall₂_same.2 fun e _ =>
          sameSlot_keyE ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc _ _ _ _ _ 0 e e rfl rfl
      have hlen : strandLen (sOf ρ) [x] = sOf ρ x := by simp [strandLen]
      obtain ⟨h1, h2⟩ := inRange_widthOut_of_sameSlot _ _ hF (sOf ρ x)
      rw [withReaders_input_reader, withReaders_output_reader, hlen]
      exact ⟨h1.2 hsh.1, h2.trans hsh.2⟩
  exact ⟨fun c => (key c).1, fun c => (key c).2, fun c y x => rfl⟩

/-! ### Where the check passes and where it fails -/

/-- **Where the check of the law of a coupon passes, its keyed program moves as the program of its role read at its
tags**, every letter with the closed slot matrices at the label of its face. -/
theorem progAtL_coupon_pass (c' : Fin T.signature.coupons) (τL : ConfigL d (1 + 2 * N))
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) (Fin.castAdd T.letters c') τL.1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (τL.2.2.getD 0 labDflt) (τL.2.2.getD 1 labDflt) = true) :
    (progAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (progsLc ρ roleOf (d := d) (nJ := nJ))
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) (Fin.castAdd T.letters
            c') τL).map Prod.fst =
      (couponLSPT ρ roleOf (d := d) c').map fun e => (localMove
        (strandTabC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2)) (frAt frL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2)) (frRAt frRL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2)) (frShAt frSh (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2))
          (plainAt plainML (faceLabel tagTr lineR τL.1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2)) σc)
        (strandTabOfC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2)) (frAt frL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2)) (frRAt frRL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2)) (frShAt frSh (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2))
          (plainAt plainML (faceLabel tagTr lineR τL.1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) e.2)) σc)
        τL.1 (closeEntry e.1)).1 := by
  rw [progAtL_coupon, List.map_map]
  apply List.ext_getElem
  · simp [couponLLc, couponLCP, couponLSP]
  · intro i h1 h2
    have hi : i < (couponLSPT ρ roleOf (d := d) c').length := by simpa using h2
    have hc : (couponLCP ρ roleOf (d := d) c')[i]'(by simpa [couponLCP, couponLSP] using hi) =
        closeEntry ((couponLSPT ρ roleOf (d := d) c')[i]'hi).1 := by
      simp [couponLCP, couponLSP]
    have hf : faceOf ρ roleOf (d := d) (Fin.castAdd T.letters c') i = ((couponLSPT ρ roleOf (d := d) c')[i]'hi).2 := by
      simp [faceOf, couponFaces, hi]
    simp only [List.getElem_map, couponLLc, List.getElem_mapIdx, Function.comp_apply]
    rw [localMoveL_key_pass ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc _ τL hchk i
      (lt_posBound ρ roleOf c' hi) _ (couponLCP_crossPlain ρ roleOf c' _ (List.getElem_mem _)), hf, hc]

/-- **Where the check of the law of a reader passes, its keyed program moves as its program over the closed tables at
the label of its left face.** -/
theorem progAtL_reader_pass (x : Fin T.letters) (τL : ConfigL d (1 + 2 * N))
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) (Fin.natAdd T.signature.coupons x) τL.1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (τL.2.2.getD 0 labDflt) (τL.2.2.getD 1 labDflt) = true) :
    (progAtL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (progsLc ρ roleOf (d := d) (nJ := nJ))
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) (Fin.natAdd T.signature.coupons x)
          τL).map Prod.fst =
      (readerLC ρ (D := d) x).map fun e => (localMove
        (strandTabC crd (xTrs tagTr lineR trXL (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1))
          (frAt frL (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1))
          (frRAt frRL (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)) (frShAt frSh (wiresLabel (tagSteps
              tagTr) (codeTrOf lineR) x₀ τL.2.1))
          (plainAt plainML (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)) σc)
        (strandTabOfC crd (xTrs tagTr lineR trXL (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1))
          (frAt frL (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1))
          (frRAt frRL (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)) (frShAt frSh (wiresLabel (tagSteps
              tagTr) (codeTrOf lineR) x₀ τL.2.1))
          (plainAt plainML (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)) σc) τL.1 e).1 := by
  rw [progAtL_reader, List.map_map, readerLLc, List.map_map]
  refine List.map_congr_left fun e he => ?_
  simp only [Function.comp_apply]
  rw [localMoveL_key_pass ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc _ τL hchk 0 (NeZero.pos _) e
    (readerLC_crossPlain ρ x e he)]
  simp [faceOf]

/-- **Where the check of the law of a labelled atom passes, its matrix in the labelled template is its strand matrix at
the label of its left face.** -/
theorem atomMatL_pass {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) a.1 (refConfigL (List.ofFn t, List.ofFn t) a.2).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL (List.ofFn t, List.ofFn t) a.2).2.1)
      ((refConfigL (List.ofFn t, List.ofFn t) a.2).2.2.getD 0 labDflt)
      ((refConfigL (List.ofFn t, List.ofFn t) a.2).2.2.getD 1 labDflt) = true) :
    atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
        (List.ofFn t, List.ofFn t) a =
      atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL (List.ofFn t, List.ofFn t) a.2).2.1) (forgetL a) := by
  obtain ⟨i, r⟩ := a
  funext y x
  simp only [atomMatL, matAtLc, atomMatAtP]
  congr 1
  induction i using Fin.addCases with
  | left c' =>
    rw [progAtL_coupon_pass ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc c' _ hchk]
    simp only [atomMovesP, forgetL, Fin.addCases_left]
    rfl
  | right x' =>
    rw [progAtL_reader_pass ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc x' _ hchk]
    simp only [atomMovesP, forgetL, Fin.addCases_right]
    rfl

/-- **Where the check of the law of a labelled atom fails, its matrix in the labelled template is zero.** -/
theorem atomMatL_fail {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) a.1 (refConfigL (List.ofFn t, List.ofFn t) a.2).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL (List.ofFn t, List.ofFn t) a.2).2.1)
      ((refConfigL (List.ofFn t, List.ofFn t) a.2).2.2.getD 0 labDflt)
      ((refConfigL (List.ofFn t, List.ofFn t) a.2).2.2.getD 1 labDflt) = false) :
    atomMatL (sOf ρ) (matAtLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc par)
      (List.ofFn t, List.ofFn t) a = 0 := by
  obtain ⟨i, r⟩ := a
  funext y x
  simp only [atomMatL, matAtLc, Matrix.zero_apply]
  induction i using Fin.addCases with
  | left c' =>
    obtain ⟨e, he, hb, hk⟩ := couponLCP_tabled ρ roleOf (d := d) c'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    refine kern_zero_of_mem par _ _ ?_ (localMoveL_key_fail ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML
        σc par
      _ _ hchk j _ hb hk) _ _
    rw [progAtL_coupon, List.map_map]
    refine List.mem_map.2 ⟨keyE ρ roleOf j (mapEntry toLetterL id ((couponLCP ρ roleOf (d := d) c')[j])), ?_, rfl⟩
    simp only [couponLLc]
    exact List.mem_iff_getElem.2 ⟨j, by simpa using hj, by simp⟩
  | right x' =>
    obtain ⟨e, he, hb, hk⟩ := readerLC_tabled ρ (d := d) x'
    refine kern_zero_of_mem par _ _ ?_ (localMoveL_key_fail ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML
        σc par
      _ _ hchk 0 _ hb hk) _ _
    rw [progAtL_reader, List.map_map, readerLLc, List.map_map]
    exact List.mem_map.2 ⟨e, he, rfl⟩

end Kernels

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
