module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainKernels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFramesL

/-!
# The entries of the plain role atoms read at their faces

See Lemma 17.27. A reader letter
whose matrices are diagonal is diagonal on the strand coordinates (`readerL_eq_diagonal`). When the reader letters they
read are diagonal, those of the lines and the grade readers of `A` (`PlainRd`), the strand matrices of a line swap and
of a collected block read at their faces are, at strand coordinates, the products of the reader entries at their inputs
and the entries of their letters (`swapProgram_atomMatAtP`, `blockP_atomMatAtP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Letters

variable {G : Type} [DecidableEq G] {n sd : ℕ} (crd : G × Fin n ↪ Fin sd) {K : Type} [Field K]

/-- **A reader letter with diagonal matrices is diagonal** on the strand coordinates. -/
theorem readerL_eq_diagonal (F : G → Matrix (Fin n) (Fin n) K) (hF : ∀ h, (F h).IsDiag) :
    readerL crd F = Matrix.diagonal (fun z => readerL crd F z z) := by
  ext z x
  rw [Matrix.diagonal_apply]
  by_cases hzx : z = x
  · subst hzx
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hzx)]
    unfold readerL gradedL
    simp only [Matrix.of_apply]
    rcases hz : dec crd z with _ | ⟨g', i'⟩ <;> rcases hx : dec crd x with _ | ⟨g, i⟩
    · rfl
    · rfl
    · rfl
    · simp only [blockL, id]
      split_ifs with hg
      · subst hg
        refine hF g' fun hi => hzx ?_
        subst hi
        rw [← (dec_eq_some crd).1 hz, ← (dec_eq_some crd).1 hx]
      · rfl

/-- The lines of a word with the labels of their left faces are as many as the lines. -/
theorem length_pairsFrom {β Gl J : Type} [_root_.Group Gl] [MulAction Gl J] (step : β → Gl) :
    ∀ (x : J) (bs : List β), (pairsFrom step x bs).length = bs.length
  | _, [] => rfl
  | x, b :: bs => by simp [pairsFrom, length_pairsFrom step (step b • x) bs]

end Letters

section Frames

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The reader slots the plain roles read**: the readers and marks of the lines and the grade readers of `A`. -/
def PlainRd (s : Slot N T.letters T.signature.coupons) : Prop :=
  (∃ m j, s = .reader (ρ.letter (CompiledLetter.ofLine m)) j) ∨ ∃ j, s = .gradeReader (ρ.letter .even) j

/-- The diagonal entry of a reader letter at a tag, a label and a strand coordinate. -/
abbrev rdDiag (s : Slot N T.letters T.signature.coupons) (v : Fin d) (l : J₀) (z : Fin sd) : Lp.K :=
  readerL crd (fun h => frRL s v h l) z z

/-- **The entries of a line swap read at its faces** with the reader letters of the lines diagonal: the reader entries
of the first line at the left face and of the second after the first, the signs of the crossings of the two lines, the
scalar letter on the first strand of the second line and the marks of the second line at the left face and of the first
after it. -/
theorem swapProgram_atomMatAtP (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ ℓ' : LineLetter N) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃ : Fin sd)
    (hy : toListS (sOf ρ) _ y = [y₀, y₁, y₂, y₃]) (hx : toListS (sOf ρ) _ x = [x₀, x₁, x₂, x₃]) :
    atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) y x =
      rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨0, by norm_num⟩)
          (refConfig (List.ofFn t, List.ofFn t) refs).1 l x₀ *
        rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨1, by norm_num⟩)
          (refConfig (List.ofFn t, List.ofFn t) refs).1 l x₁ *
        rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨0, by norm_num⟩)
          (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ l) x₂ *
        rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨1, by norm_num⟩)
          (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ l) x₃ *
        (bitSign (K := Lp.K) (par x₁ * par x₂) * bitSign (K := Lp.K) (par x₀ * par x₂) *
          bitSign (K := Lp.K) (par x₁ * par x₃) * bitSign (K := Lp.K) (par x₀ * par x₃)) *
        (rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨2, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 l y₀ *
          plainML (.swap ℓ ℓ') l y₀ x₂ *
          (if y₁ = x₃ then rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨3, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 l y₁ else 0) *
          (if y₂ = x₀ then rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨2, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ' l) y₂ else 0) *
          (if y₃ = x₁ then rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨3, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ' l) y₃ else 0)) := by
  rw [atomMatAtP_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.swap ℓ ℓ') t refs l y x, hy,
    hx]
  simp only [roleProgAtP, roleProgT, progMovesT_append, progMovesT_at, progMoves_strandReaders, progMoves_swap,
    progMoves_lineMarks, faceLabel_nil, faceLabel_line, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, swapMoves, swapCrosses, TMove.toMove, Nat.zero_mod, Nat.reduceMod,
    Nat.reduceAdd, zero_add]
  rw [readerL_eq_diagonal crd (fun h => frRAt frRL l (.reader (ρ.letter (.ofLine ℓ)) ⟨0, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL l (.reader (ρ.letter (.ofLine ℓ)) ⟨1, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL (lineR ℓ l) (.reader (ρ.letter (.ofLine ℓ')) ⟨0, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL (lineR ℓ l) (.reader (ρ.letter (.ofLine ℓ')) ⟨1, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL l (.reader (ρ.letter (.ofLine ℓ')) ⟨2, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL l (.reader (ρ.letter (.ofLine ℓ')) ⟨3, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL (lineR ℓ' l) (.reader (ρ.letter (.ofLine ℓ)) ⟨2, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL (lineR ℓ' l) (.reader (ρ.letter (.ofLine ℓ)) ⟨3, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    kern_swapP_apply]

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
