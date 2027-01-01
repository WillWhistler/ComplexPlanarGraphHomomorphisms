module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFramesL

/-!
# Labelled frames of the collected blocks read at their tags

See Lemma 17.27. A collected block read at its tag puts the
strands of its `A` at the transition of the reader of the `A` (`blockProgram_track`), and creates its lines by cups in front,
the cup of each line drawn at the face after the lines before it (`progMovesT_lineCups`): the labels of the faces start
at the label of the left face and each line steps them by its permutation (`pairsFrom`). With the cup of every line at
a label having entries only at the coordinate of the line at that label (`eq_flatMap_of_lineCupPairs`), the lines of
the output are at the coordinates of their labels. The law steps the lines by their permutations and the `A` by the
transition of the tag on both sides. So the `A` of the output runs between the same labels as the `A` of the input,
and the lines are supported along the output path when each line is supported at its coordinate between every label and
its image (`suppW_lines`). This gives labelled frames with reflections of a block (`blockFramesL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace LabelProp

section Steps

variable {Gl : Type} [_root_.Group Gl] {Λ : Type} [MulAction Gl Λ]

/-- **Prescribed steps of a concatenation**: those of the first part, and those of the second from its position. -/
theorem stepsOK_append : ∀ (l₁ l₂ : List (Option Gl)) (f : ℕ → Λ),
    StepsOK (l₁ ++ l₂) f ↔ StepsOK l₁ f ∧ StepsOK l₂ (fun i => f (l₁.length + i))
  | [], l₂, f => by simp [StepsOK]
  | c :: l₁, l₂, f => by
    simp only [List.cons_append, StepsOK, stepsOK_append l₁ l₂ (fun i => f (i + 1)), List.length_cons]
    have e : (fun i => f (l₁.length + i + 1)) = fun i => f (l₁.length + 1 + i) := by
      funext i; congr 1; omega
    rw [e, and_assoc]

end Steps

end LabelProp

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Track

variable {G : Type} [CommGroup G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-- **The `A` of a collected block read at its tag**: at a nonzero kernel entry of its reader letters and its letters
on `A`, both strands are at the transition of the reader, on the input and on the output. -/
theorem blockProgram_track (Ar : ℕ → Matrix (Fin sd) (Fin sd) K) (g : G) (hAr : ∀ j, TrLetter crd (Ar j) g g)
    (M₀ M₁ : Matrix (Fin sd) (Fin sd) K) (h₀ : KeepLetter crd M₀) (h₁ : KeepLetter crd M₁) (xs v : List (Fin sd))
    (hx : xs.length = 2)
    (hk : kern par ((readerTMoves 0 Ar g 2).map TMove.toMove ++ [Move.mat 0 M₀, Move.mat 1 M₁]) v xs ≠ 0) :
    trList crd xs = [some g, some g] ∧ trList crd v = [some g, some g] := by
  have h0 : SuppIn (delta (K := K) xs) fun w => True ∧ trList crd w = trList crd xs :=
    suppIn_mono (suppIn_delta xs) fun w hw => ⟨trivial, by rw [hw]⟩
  have h1 := track_run crd par _ (readerTMoves_good crd 0 Ar g 2 hAr) h0
  have h2 := trackRun_keep crd par [(0, M₀), (1, M₁)] (by simp [h₀, h₁]) h1
  rw [kern, run_append] at hk
  obtain ⟨⟨-, hneeds⟩, hv⟩ := h2 v (by simpa using hk)
  obtain ⟨hafter, hμs⟩ := diag_track _ (readerTMoves_diag 0 Ar g 2) _ hneeds
  have n := readerTMoves_needs 0 Ar g 2 (trList crd xs) hμs
  have hxs : trList crd xs = [some g, some g] := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 2
    · interval_cases i
      · simpa using n 0 (by norm_num)
      · simpa using n 1 (by norm_num)
    · rw [List.getElem?_eq_none (by simp [trList, hx]; omega), List.getElem?_eq_none (by simp; omega)]
  exact ⟨hxs, by rw [hv, hafter, hxs]⟩

end Track

section Lines

variable {G : Type} [CommGroup G] [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (s : Fin n → ℕ)
  (sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop) {β Gl : Type} [_root_.Group Gl] [MulAction Gl J₀] (a : Fin n)
  (lt : β → Fin n) (tr : β → Gl) (cL : ∀ b, J₀ → Fin (strandDim (d := sd) s (lt b)))

/-- **A word reading the coordinates of lines at their labels followed by a letter is supported along a path** whose
steps at the lines are their steps, when each line is supported at its coordinate at a label between that label and its
step, and the last letter is supported at the last two labels. -/
theorem suppW_lines (hL : ∀ b (l : J₀), grSuppOn crd s sp (lt b) l (tr b • l) (cL b l)) :
    ∀ (bs : List β) (q : Path J₀ (bs.map lt ++ [a])) (y : WordIdx (strandDim (d := sd) s) (bs.map lt ++ [a]))
      (w : List (Fin sd)),
      toListS s (bs.map lt ++ [a]) y = (pairsFrom tr (lab q 0) bs).flatMap (fun p => digits s (lt p.1) (cL p.1 p.2)) ++ w →
      StepsOK (bs.map fun b => some (tr b)) (lab q) →
      (∀ cA : Fin (strandDim (d := sd) s a), digits s a cA = w →
        grSuppOn crd s sp a (lab q bs.length) (lab q (bs.length + 1)) cA) →
      suppW (grSuppOn crd s sp) (bs.map lt ++ [a]) q y
  | [], q, y, w, e, _, hA => by
    change digits s a y.1 ++ [] = [] ++ w at e
    have hA' := hA y.1 (by simpa using e)
    refine ⟨?_, trivial⟩
    simpa [lab] using hA'
  | b :: bs, q, y, w, e, ⟨h1, h2⟩, hA => by
    obtain ⟨y₁, y₂⟩ := y
    have hq := h1 (tr b) rfl
    change digits s (lt b) y₁ ++ toListS s (bs.map lt ++ [a]) y₂ =
      (pairsFrom tr (lab q 0) (b :: bs)).flatMap (fun p => digits s (lt p.1) (cL p.1 p.2)) ++ w at e
    rw [pairsFrom, List.flatMap_cons, List.append_assoc, ← hq] at e
    obtain ⟨e₁, e₂⟩ := List.append_inj e (by rw [length_digits, length_digits])
    have hq0 : lab (fun t : Fin ((bs.map lt ++ [a]).length + 1) => q t.succ) 0 = lab q 1 :=
      lab_succ (x := lt b) (w := bs.map lt ++ [a]) q 0 (by simp)
    refine ⟨?_, suppW_lines hL bs (fun t => q t.succ) y₂ w (by rw [hq0]; exact e₂) ?_ ?_⟩
    · have key : grSuppOn crd s sp (lt b) (lab q 0) (lab q 1) y₁ := by
        rw [hq, digits_injective s (lt b) e₁]
        exact hL b (lab q 0)
      simpa [lab] using key
    · refine (stepsOK_congr _ _ _ fun i hi => ?_).1 h2
      exact (lab_succ (x := lt b) (w := bs.map lt ++ [a]) q i (by simp at hi ⊢; omega)).symm
    · intro cA hcA
      have h := hA cA hcA
      have e1 : lab (fun t : Fin ((bs.map lt ++ [a]).length + 1) => q t.succ) bs.length = lab q (bs.length + 1) :=
        lab_succ (x := lt b) (w := bs.map lt ++ [a]) q bs.length (by simp)
      have e2 : lab (fun t : Fin ((bs.map lt ++ [a]).length + 1) => q t.succ) (bs.length + 1) =
          lab q (bs.length + 1 + 1) :=
        lab_succ (x := lt b) (w := bs.map lt ++ [a]) q (bs.length + 1) (by simp)
      rw [e1, e2]
      simpa using h

end Lines

section Law

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} (lineS : LineLetter N → Gl) {d : ℕ} (tagS : Fin d → Gl)
  (words : W → List (LineLetter N))

/-- The constraints of a collected block: the lines of its word by their steps, and its `A` by the first tag on both
sides. -/
theorem roleCsP_block (w : W) (τ : Config d) :
    roleCsP lineS tagS words (.block w) τ =
      ([some (tagS τ.1)], (words w).map (fun ℓ => some (lineS ℓ)) ++ [some (tagS τ.1)]) := by
  have e : roleTagsP tagS (.block w : CompiledRole N W) τ = [tagS τ.1, tagS τ.1] := by
    simp [roleTagsP, isGuardedRole, keepsTag]
  have hw : ∀ (ts : List Gl) (ls : List (LineLetter N)),
      (wordCs lineS ts (ls.map CompiledLetter.ofLine ++ [CompiledLetter.even])).1 =
        ls.map (fun ℓ => some (lineS ℓ)) ++ [ts.head?] := by
    intro ts ls
    induction ls with
    | nil => simp [wordCs]
    | cons ℓ ls ih => simp [wordCs, CompiledLetter.ofLine, ih]
  simp only [roleCsP, e, CompiledRole.input, CompiledRole.output]
  rw [hw]
  simp [wordCs]

end Law

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- The letters of the labelled program of a block. -/
theorem block_letters (w : W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l =
      ((readerTMoves 0 (fun j => readerL crd fun h => frRL (.gradeReader (ρ.letter .even)
          ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) (cfgTag t refs).1 h l) (cfgTr tagTr t refs).1 2).map
          TMove.toMove ++
        [Move.mat 0 (plainML (.blockA (ρ.coupon (.block w)) 0) l),
          Move.mat 1 (plainML (.blockA (ρ.coupon (.block w)) 1) l)]) ++
      (pairsFrom lineR l (ρ.words w)).reverse.map fun p => Move.cup 0 (plainML (.lineCup p.1) p.2) := by
  simp only [roleProgAtP, roleProgT, progMovesT_append, progMovesT_at, faceLabel_nil]
  rw [progMovesT_lineCups, faceLabel_nil, progMoves_append, progMoves_gradeReaders]
  congr 1
  simp [progMoves, progMoves_slotE, tabLetter, Slot.Plain, readerTMoves, TMove.toMove, List.map_map,
    Function.comp_def]

/-- **Labelled frames with reflections of a collected block read at its tag** (Lemma 17.27 and Section 17): the reading
of its labelled strand matrix; the reader letters of `A` at every label on the diagonal of the transition of their
tag; its letters on `A` keeping the transitions of their strands; the cup of every line of its word at every label
with entries only at the coordinate of the line at that label, supported between the label and its image under the
line; and at every label `l` the index tuples of the `A` of every nonzero entry of its program at the transition `g`
of its tag, on the output after the lines at the coordinates of their labels and on the input, in the support at `(l,
g • l)`. -/
def blockFramesL (hinj : ∀ k, roleOf (ρ.coupon k) = k) (w : W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)) {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z))
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (hidx : ∀ i, idx (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) i < kt)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a))))
    (hG : ∀ a, RReal (Gm a)) (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a))
    (hform : LFormP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) (kt := kt) Fr legs idx Ψ)
    (hRA : ∀ (l : J₀) j v h, h ≠ tagTr v → frRL (.gradeReader (ρ.letter .even) j) v h l = 0)
    (hBA : ∀ (l : J₀) j, KeepLetter crd (plainML (.blockA (ρ.coupon (.block w)) j) l))
    (cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ))))
    (hcup : ∀ (l : J₀) ℓ y x, plainML (.lineCup ℓ) l y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l))
    (hLine : ∀ ℓ (l : J₀), grSuppOn crd (sOf ρ) Fr.sp (ρ.letter (CompiledLetter.ofLine ℓ)) l (lineR ℓ l) (cL ℓ l))
    (hAout : ∀ (t : Fin kt → Fin d) (l : J₀) (ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n) (xs : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l)
        ((pairsFrom lineR l (ρ.words w)).flatMap
            (fun p => digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2)) ++
          digits (sOf ρ) (ρ.letter .even) (trCoord crd (cfgTr tagTr t refs).1 ι')) xs) ≠ 0 →
      Fr.sp (ρ.letter .even) l ((cfgTr tagTr t refs).1 • l) (cfgTr tagTr t refs).1 ι')
    (hAkill : ∀ (t : Fin kt → Fin d) (l : J₀) (ι : Fin (sOf ρ (ρ.letter .even)) → Fin n) (ys : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l)
        ys (digits (sOf ρ) (ρ.letter .even) (trCoord crd (cfgTr tagTr t refs).1 ι))) ≠ 0 →
      Fr.sp (ρ.letter .even) l ((cfgTr tagTr t refs).1 • l) (cfgTr tagTr t refs).1 ι) :
    AtomFramesL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) σ
      {(Fin.castAdd T.letters (ρ.coupon (.block w)), refs)} kt
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) := by
  classical
  -- the nonzero entries of the program at a label: the lines in front at the coordinates of their labels, then an `A`
  -- at the transition of the tag
  have hdecomp : ∀ (t : Fin kt → Fin d) (l : J₀) (ys xs : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l) ys xs) ≠ 0 →
      xs.length = 2 →
      ∃ v, ys = (pairsFrom lineR l (ρ.words w)).flatMap
          (fun p => digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2)) ++ v ∧
        trList crd xs = [some (cfgTr tagTr t refs).1, some (cfgTr tagTr t refs).1] ∧
        trList crd v = [some (cfgTr tagTr t refs).1, some (cfgTr tagTr t refs).1] := by
    intro t l ys xs hne hx
    have hk : kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l)
        ys xs ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    rw [block_letters ρ tagTr lineR trXL crd frL frRL frSh plainML] at hk
    obtain ⟨v, hv, hkv⟩ := eq_flatMap_of_lineCupPairs (fun p : LineLetter N × J₀ => plainML (.lineCup p.1) p.2)
      (fun p => digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2)) (fun p y x h => hcup p.2 p.1 y x h)
      _ _ _ (lineCupPairs_of_kern par (fun p : LineLetter N × J₀ => plainML (.lineCup p.1) p.2) _
        (pairsFrom lineR l (ρ.words w)) xs ys hk)
    obtain ⟨h1, h2⟩ := blockProgram_track crd par _ (cfgTr tagTr t refs).1 (fun j => by
        rw [readerL_eq_moveL crd _ (cfgTr tagTr t refs).1 fun h hh => hRA l _ _ h hh]
        exact trLetter_gradedL_moveL crd _ _ _) _ _ (hBA l 0) (hBA l 1) xs v hx hkv
    exact ⟨v, hv, h1, h2⟩
  -- the law: the `A` steps by the tag on both sides, the lines by their permutations
  have hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) p = some q →
      lab p 1 = (cfgTr tagTr t refs).1 • lab p 0 ∧ q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) ∧
        StepsOK ((ρ.words w).map (fun ℓ => some (lineR ℓ)) ++
          [some (tagSteps tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1)]) (lab q) := by
    intro t p q hl
    obtain ⟨h0, h1, hp, hq⟩ := fibreLawP_adm lineR (tagSteps tagTr) ρ roleOf _ hl
    rw [atomCsP_coupon, hinj, roleCsP_block] at hp hq
    exact ⟨hp.1 _ rfl, h0, h1, hq⟩
  refine compiledFramesLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par _ Fr hσ legs idx hidx Ψ Gm hG hdec
    hform (fun t p q hl y c hne => ?_) (fun t p q hl y c hne => ?_)
  · -- the output
    have hk' := kern_ne_of_atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) hinj (.block
        w) t
      refs (p 0) hne
    obtain ⟨hp1, hq0, hql, hsteps⟩ := hlaw t p q hl
    have hlenc : (toListS (sOf ρ) _ c).length = 2 := by
      rw [length_toListS, block_input ρ w]; simp [strandLen, sOf_even]
    obtain ⟨v, hv, -, hvtr⟩ := hdecomp t (p 0) _ _ hk' hlenc
    have hA := hAout t (p 0)
    clear hne hl hlenc
    revert p q y c
    rw [block_input ρ w, block_output ρ w]
    intro p q y c hk' hp1 hq0 hql hsteps hv hA
    rw [stepsOK_append] at hsteps
    obtain ⟨hlines, hlast⟩ := hsteps
    have hq0' : lab q 0 = p 0 := by rw [lab_zero, hq0]
    refine suppW_lines crd (sOf ρ) Fr.sp (ρ.letter .even) (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) lineR cL
      (fun ℓ l => by rw [Equiv.Perm.smul_def]; exact hLine ℓ l) (ρ.words w) q y v (by rw [hq0']; exact hv)
      (by simpa using hlines) fun cA hcA => ?_
    have hm : lab q ((ρ.words w).length + 1) = (cfgTr tagTr t refs).1 • lab q (ρ.words w).length := by
      have := hlast.1 _ rfl
      simpa [List.length_map] using this
    have hqlast : lab q ((ρ.words w).length + 1) = (cfgTr tagTr t refs).1 • p 0 := by
      have e1 : lab q ((ρ.words w).length + 1) = q (Fin.last _) := by
        rw [← lab_last q]; simp
      have e2 : p (Fin.last _) = lab p 1 := by rw [← lab_last p]; rfl
      rw [e1, hql, e2, hp1, lab_zero]
    have hqm : lab q (ρ.words w).length = p 0 := smul_left_cancel _ (hm.symm.trans hqlast)
    rw [hqm, hqlast]
    obtain ⟨ι', hι'⟩ := trCoord_of_digits crd (sOf ρ) (ρ.letter .even) (cfgTr tagTr t refs).1 cA (by
      rw [hcA]
      exact forall_crd_of_trList crd fun t' ht' => by
        rw [hvtr] at ht'
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ht'
        exact ht')
    refine ⟨_, ι', hA ι' (toListS (sOf ρ) _ c) ?_, hι'⟩
    rw [hι', hcA, ← hv]
    exact hk'
  · -- the input
    have hk' := kern_ne_of_atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) hinj (.block
        w) t
      refs (p 0) hne
    obtain ⟨hp1, -, -, -⟩ := hlaw t p q hl
    have hlenc : (toListS (sOf ρ) _ c).length = 2 := by
      rw [length_toListS, block_input ρ w]; simp [strandLen, sOf_even]
    obtain ⟨v, -, hxtr, -⟩ := hdecomp t (p 0) _ _ hk' hlenc
    have hK := hAkill t (p 0)
    clear hne hl hlenc
    revert p c
    rw [block_input ρ w]
    intro p c hk' hp1 hxtr hK
    rw [toListS_one] at hxtr hk'
    obtain ⟨ι, hι⟩ := trCoord_of_digits crd (sOf ρ) (ρ.letter .even) (cfgTr tagTr t refs).1 c.1
      (forall_crd_of_trList crd fun t' ht' => by
        rw [hxtr] at ht'
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ht'
        exact ht')
    refine ⟨⟨_, ι, ?_, hι⟩, trivial⟩
    have hp1' : p (Fin.succ 0) = (cfgTr tagTr t refs).1 • p 0 := by simpa [lab] using hp1
    rw [hp1']
    exact hK ι (toListS (sOf ρ) _ y) (by rw [hι]; exact hk')

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
