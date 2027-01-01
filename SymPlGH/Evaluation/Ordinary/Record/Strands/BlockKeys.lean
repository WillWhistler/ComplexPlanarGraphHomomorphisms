module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.SwapKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainBlockL

/-!
# The collected block from letters read off by keys

See Lemmas 17.27 and 17.26. The strand matrix of a
collected block read at its faces at strand lists beginning with the strands of its lines at their labels is the
product of the entries of the cups of its lines there times the grade reader entries of its input `A` times its two
letters on the strands of `A` (`blockProgram_kern_codes`); at every other strand list of the right lengths it vanishes, when
the cups admit only the strands of the lines (`blockProgram_kern_eq_zero`). With a gate, the cups at the strands of the lines
and the grade readers of `A`, the strand matrix is the gate times the value of the letters at their positions, when the
letters keep the transitions and the grade readers of `A` vanish off the transition of the tag
(`blockProgram_kern_eq_posVal`); the condition and the positions determine the strand lists (`blockPos_det`). With the
letters read off by keys from the union of the blocks of the tags of one grade, the form of the block holds
(`block_lformP_of_keys`) and its entries have their tuples of `A` in the supports (`block_out_of_keys`,
`block_kill_of_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-- A list of length two lists its two entries. -/
theorem list_eq_of_length_two {α : Type} {l : List α} (h : l.length = 2) : ∃ a₀ a₁, l = [a₀, a₁] := by
  rcases l with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, l⟩⟩⟩ <;> simp at h
  exact ⟨a₀, a₁, rfl⟩

/-! ## Conditions and positions -/

section Positions

variable {G : Type} [DecidableEq G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)

/-- **The condition of a collected block at strand coordinates**: the output begins with the strands `cs` of the
lines, and the two strands of `A` sit at `g` at both ends. -/
def BlockCond (g : G) (cs : List (Fin sd)) (ys xs : List (Fin sd)) : Prop :=
  ys = cs ++ [crd (g, crdAt crd ys cs.length), crd (g, crdAt crd ys (cs.length + 1))] ∧
    xs = [crd (g, crdAt crd xs 0), crd (g, crdAt crd xs 1)]

/-- **The positions of the letters of a collected block**, the output strands of `A` after `L` strands of lines: the
row letter on the first strands of `A`, the column letter on the second. -/
def blockPos (L : ℕ) : Fin 2 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun ys xs => (crdAt crd ys L, crdAt crd xs 0), fun ys xs => (crdAt crd ys (L + 1), crdAt crd xs 1)]

omit [DecidableEq G] in
/-- The condition and the positions of a collected block determine the strand lists. -/
theorem blockPos_det (g : G) (cs : List (Fin sd)) (ys xs ys' xs' : List (Fin sd)) (h : BlockCond crd g cs ys xs)
    (h' : BlockCond crd g cs ys' xs') (hp : ∀ j, blockPos crd cs.length j ys xs = blockPos crd cs.length j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 := hp 0
  have h1 := hp 1
  simp only [blockPos, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq] at h0 h1
  constructor
  · rw [hy, hy', h0.1, h1.1]
  · rw [hx, hx', h0.2, h1.2]

variable {K : Type} [Field K]

/-- **The letters of a collected block at strands of `A` at `g`** are the value of the letters at their positions,
the output beginning with the strands `cs` of the lines. -/
theorem block_prod_eq_posVal (g : G) (cs : List (Fin sd)) (Mg : G → Fin 2 → Matrix (Fin n) (Fin n) K)
    (a₀ a₁ : Fin sd) (μ₀ μ₁ : Fin n) :
    gradedL crd (blockL id fun h => Mg h 0) a₀ (crd (g, μ₀)) *
        gradedL crd (blockL id fun h => Mg h 1) a₁ (crd (g, μ₁)) =
      posVal (BlockCond crd g cs) (blockPos crd cs.length) (Mg g) (cs ++ [a₀, a₁]) [crd (g, μ₀), crd (g, μ₁)] := by
  by_cases hc : ∃ ν₀ ν₁, a₀ = crd (g, ν₀) ∧ a₁ = crd (g, ν₁)
  · obtain ⟨ν₀, ν₁, rfl, rfl⟩ := hc
    have hcond : BlockCond crd g cs (cs ++ [crd (g, ν₀), crd (g, ν₁)]) [crd (g, μ₀), crd (g, μ₁)] := by
      simp [BlockCond, crdAt, crdIdx_crd]
    unfold posVal
    rw [ite_eq_left hcond, Fin.prod_univ_two]
    simp [blockPos, crdAt, crdIdx_crd, gradedL_blockL_id_crd]
  · have hc' : ¬ BlockCond crd g cs (cs ++ [a₀, a₁]) [crd (g, μ₀), crd (g, μ₁)] := by
      intro h
      apply hc
      obtain ⟨hy, -⟩ := h
      have hy' := List.append_cancel_left hy
      simp only [List.cons.injEq] at hy'
      exact ⟨_, _, hy'.1, hy'.2.1⟩
    unfold posVal
    rw [ite_eq_right hc']
    by_contra hne
    apply hc
    simp only [mul_eq_zero, not_or] at hne
    obtain ⟨h0, h1⟩ := hne
    obtain ⟨ν₀, e0⟩ := exists_of_gradedL_blockL_ne crd h0
    obtain ⟨ν₁, e1⟩ := exists_of_gradedL_blockL_ne crd h1
    exact ⟨ν₀, ν₁, e0, e1⟩

/-- **A gated value of a collected block is the gated value of its letters at their positions**, when a nonzero gate
puts the input strands of `A` at `g`. -/
theorem block_val_posVal (g : G) (cs : List (Fin sd)) (Mg : G → Fin 2 → Matrix (Fin n) (Fin n) K) (Gt : K)
    (a₀ a₁ x₀ x₁ : Fin sd) (hG : Gt ≠ 0 → (∃ μ, x₀ = crd (g, μ)) ∧ ∃ μ, x₁ = crd (g, μ)) :
    Gt * (1 * (gradedL crd (blockL id fun h => Mg h 0) a₀ x₀ * gradedL crd (blockL id fun h => Mg h 1) a₁ x₁)) =
      Gt * (1 * posVal (BlockCond crd g cs) (blockPos crd cs.length) (Mg g) (cs ++ [a₀, a₁]) [x₀, x₁]) := by
  by_cases hg : Gt = 0
  · rw [hg, zero_mul, zero_mul]
  obtain ⟨⟨μ₀, e0⟩, ⟨μ₁, e1⟩⟩ := hG hg
  rw [e0, e1, block_prod_eq_posVal]

end Positions

/-! ## The program of a collected block -/

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ))))

/-- **The strands of the lines of a collected block** at a label: the strands of every line at the label of its left
face. -/
def blockCodes (w : W) (l : J₀) : List (Fin sd) :=
  (pairsFrom lineR l (ρ.words w)).flatMap fun p => digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2)

/-- The strand pairs of the lines of a collected block at a label, from the last line to the first. -/
def blockPairs (w : W) (l : J₀) : List (Fin sd × Fin sd) :=
  ((pairsFrom lineR l (ρ.words w)).map fun p =>
    ((digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2)).getD 0 0,
      (digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2)).getD 1 0)).reverse

/-- **The cups of the lines of a collected block** at a label, at the strands of the lines. -/
def blockCupVal (w : W) (l : J₀) : Lp.K :=
  (((pairsFrom lineR l (ρ.words w)).reverse.zip (blockPairs ρ lineR cL w l)).map fun pv =>
    plainML (.lineCup pv.1.1) pv.1.2 pv.2.2 pv.2.1).prod

/-- **The gate of a collected block at strand lists**: the cups of its lines when the output begins with the strands of
the lines, and the reader entries of its input `A`. -/
def blockGate (w : W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (ys xs : List (Fin sd)) : Lp.K :=
  (if ys.take (2 * (ρ.words w).length) = blockCodes ρ lineR cL w l then blockCupVal ρ lineR plainML cL w l else 0) *
    (rdDiag crd frRL (.gradeReader (ρ.letter .even) ⟨0, by norm_num⟩)
        (refConfig (List.ofFn t, List.ofFn t) refs).1 l (xs.getD 0 0) *
      rdDiag crd frRL (.gradeReader (ρ.letter .even) ⟨1, by norm_num⟩)
        (refConfig (List.ofFn t, List.ofFn t) refs).1 l (xs.getD 1 0))

omit [CommGroup G] [Fintype G] [DecidableEq G] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- The strands of the lines of a collected block are its strand pairs, from the first line to the last. -/
theorem blockPairs_flatMap (w : W) (l : J₀) :
    ((blockPairs ρ lineR cL w l).reverse.flatMap fun v => [v.1, v.2]) = blockCodes ρ lineR cL w l := by
  unfold blockPairs blockCodes
  rw [List.reverse_reverse, List.flatMap_map]
  congr 1
  funext p
  obtain ⟨a₀, a₁, h⟩ := list_eq_of_length_two (l := digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2))
    (by rw [length_digits, sOf_ofLine])
  rw [h]
  rfl

omit [CommGroup G] [Fintype G] [DecidableEq G] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- The strands of the lines of a collected block are two per line. -/
theorem length_blockCodes (w : W) (l : J₀) :
    (blockCodes ρ lineR cL w l).length = 2 * (ρ.words w).length := by
  have h : ∀ L : List (Fin sd × Fin sd), (L.flatMap fun v => [v.1, v.2]).length = 2 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons, List.length_cons,
        List.length_nil]
      ring
  rw [← blockPairs_flatMap, h, List.length_reverse, blockPairs, List.length_reverse, List.length_map, length_pairsFrom]

omit [Fintype G] in
/-- **The kernel of the program of a collected block at strand pairs of its lines**: the cups at the pairs, the reader
entries of `A` and its letters, with the reader letters it reads diagonal. The pairs are listed from the last line to
the first. -/
theorem blockProgram_kern_list (w : W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag) (vs : List (Fin sd × Fin sd))
    (hvs : vs.length = (ρ.words w).length) (a₀ a₁ x₀ x₁ : Fin sd) :
    kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l)
        ((vs.reverse.flatMap fun v => [v.1, v.2]) ++ [a₀, a₁]) [x₀, x₁] =
      (((pairsFrom lineR l (ρ.words w)).reverse.zip vs).map fun pv =>
          plainML (.lineCup pv.1.1) pv.1.2 pv.2.2 pv.2.1).prod *
        (rdDiag crd frRL (.gradeReader (ρ.letter .even) ⟨0, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 l x₀ *
          rdDiag crd frRL (.gradeReader (ρ.letter .even) ⟨1, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 l x₁ *
          (plainML (.blockA (ρ.coupon (.block w)) 0) l a₀ x₀ * plainML (.blockA (ρ.coupon (.block w)) 1) l a₁ x₁)) := by
  have hlen : ((pairsFrom lineR l (ρ.words w)).reverse).length = vs.length := by
    rw [List.length_reverse, length_pairsFrom, hvs]
  have hcs : ((pairsFrom lineR l (ρ.words w)).reverse.map fun p => Move.cup 0 (plainML (.lineCup p.1) p.2)) =
      ((((pairsFrom lineR l (ρ.words w)).reverse.zip vs).map fun pv =>
        (plainML (.lineCup pv.1.1) pv.1.2, pv.2.1, pv.2.2)).map fun c => Move.cup (K := Lp.K) 0 c.1) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_fst_zip (l₂ := vs) hlen.le]
    rw [List.map_map]
    rfl
  have hws : (vs.reverse.flatMap fun v => [v.1, v.2]) =
      (((((pairsFrom lineR l (ρ.words w)).reverse.zip vs).map fun pv =>
        (plainML (.lineCup pv.1.1) pv.1.2, pv.2.1, pv.2.2)).reverse).flatMap fun c => [c.2.1, c.2.2]) := by
    rw [← List.map_reverse, List.flatMap_map]
    conv_lhs => rw [← List.map_snd_zip (l₁ := (pairsFrom lineR l (ρ.words w)).reverse) hlen.ge]
    rw [← List.map_reverse, List.flatMap_map]
  have hp : roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l =
      [Move.mat 0 (readerL crd fun h => frRAt frRL l (.gradeReader (ρ.letter .even) ⟨0, by norm_num⟩)
          (refConfig (List.ofFn t, List.ofFn t) refs).1 h),
        Move.mat 1 (readerL crd fun h => frRAt frRL l (.gradeReader (ρ.letter .even) ⟨1, by norm_num⟩)
          (refConfig (List.ofFn t, List.ofFn t) refs).1 h),
        Move.mat 0 (plainML (.blockA (ρ.coupon (.block w)) 0) l),
        Move.mat 1 (plainML (.blockA (ρ.coupon (.block w)) 1) l)] ++
      (pairsFrom lineR l (ρ.words w)).reverse.map fun p => Move.cup 0 (plainML (.lineCup p.1) p.2) := by
    simp only [roleProgAtP, roleProgT]
    rw [progMovesT_append, progMovesT_at, progMoves_append, progMoves_gradeReaders, progMovesT_lineCups]
    simp only [progMoves, List.map_cons, List.map_nil, progMoves_slotE, tabLetter, Slot.Plain, faceLabel_nil,
      show List.range 2 = [0, 1] from rfl, List.cons_append, List.nil_append, ↓reduceIte,
      show ((1 : Fin 4) = 0) = False from by decide, Nat.zero_mod, Nat.one_mod, zero_add]
  rw [hp, readerL_eq_diagonal crd (fun h => frRAt frRL l (.gradeReader (ρ.letter .even) ⟨0, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inr ⟨_, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL l (.gradeReader (ρ.letter .even) ⟨1, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inr ⟨_, rfl⟩)),
    hcs, hws, kern_append_cups0, kern_blockA_apply, List.map_map]
  rfl

omit [Fintype G] in
/-- **The kernel of the program of a collected block at the strands of its lines** is the cups of the lines times the
reader entries of `A` times its letters. -/
theorem blockProgram_kern_codes (w : W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag) (a₀ a₁ x₀ x₁ : Fin sd) :
    kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l)
        (blockCodes ρ lineR cL w l ++ [a₀, a₁]) [x₀, x₁] =
      blockCupVal ρ lineR plainML cL w l *
        (rdDiag crd frRL (.gradeReader (ρ.letter .even) ⟨0, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 l x₀ *
          rdDiag crd frRL (.gradeReader (ρ.letter .even) ⟨1, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 l x₁ *
          (plainML (.blockA (ρ.coupon (.block w)) 0) l a₀ x₀ * plainML (.blockA (ρ.coupon (.block w)) 1) l a₁ x₁)) := by
  rw [← blockPairs_flatMap]
  exact blockProgram_kern_list ρ tagTr lineR trXL crd frL frRL frSh plainML par w t refs l hRd _
    (by rw [blockPairs, List.length_reverse, List.length_map, length_pairsFrom]) a₀ a₁ x₀ x₁

/-- **A nonzero entry of the program of a collected block** begins with the strands of its lines and continues with a
nonzero entry of the program of its readers and letters of `A`, when its cups admit only the strands of the lines. -/
theorem blockProgram_kern_split (w : W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (hcup : ∀ (l' : J₀) ℓ y x, plainML (.lineCup ℓ) l' y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l'))
    (ys xs : List (Fin sd))
    (hk : kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l) ys xs ≠ 0) :
    ∃ v, ys = blockCodes ρ lineR cL w l ++ v ∧ v.length = xs.length := by
  rw [block_letters ρ tagTr lineR trXL crd frL frRL frSh plainML] at hk
  obtain ⟨v, hv, hkv⟩ := eq_flatMap_of_lineCupPairs (fun p : LineLetter N × J₀ => plainML (.lineCup p.1) p.2)
    (fun p => digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2)) (fun p y x h => hcup p.2 p.1 y x h)
    _ _ _ (lineCupPairs_of_kern par (fun p : LineLetter N × J₀ => plainML (.lineCup p.1) p.2) _
      (pairsFrom lineR l (ρ.words w)) xs ys hk)
  refine ⟨v, hv, length_eq_of_kern_ne par ?_ hkv⟩
  intro μ hμ
  simp only [readerTMoves, List.map_map, List.mem_append, List.mem_map, List.mem_range, Function.comp_apply,
    List.mem_cons, List.mem_nil_iff, or_false] at hμ
  rcases hμ with ⟨j, -, rfl⟩ | rfl | rfl <;> trivial

/-- **The program of a collected block vanishes at outputs not beginning with the strands of its lines**, when its
cups admit only the strands of the lines. -/
theorem blockProgram_kern_eq_zero (w : W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (hcup : ∀ (l' : J₀) ℓ y x, plainML (.lineCup ℓ) l' y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l'))
    (ys xs : List (Fin sd)) (hc : ys.take (2 * (ρ.words w).length) ≠ blockCodes ρ lineR cL w l) :
    kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l) ys xs = 0 := by
  by_contra hk
  obtain ⟨v, hv, -⟩ := blockProgram_kern_split ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l hcup ys xs hk
  apply hc
  rw [hv, ← length_blockCodes ρ lineR cL w l, List.take_left']
  rfl

/-- **The value of a collected block at strand lists of the right lengths is its gate times the value of its letters
at their positions**, when its letters keep the transitions, its grade readers of `A` vanish off the transition of the
tag, its reader letters are diagonal and its cups admit only the strands of the lines. -/
theorem blockProgram_kern_eq_posVal [NeZero n] (w : W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (Mg : G → Fin 2 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : ∀ j, plainML (.blockA (ρ.coupon (.block w)) j) l = gradedL crd (blockL id fun h => Mg h j))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hRA : ∀ (j : Fin 4) v h, h ≠ tagTr v → frRL (.gradeReader (ρ.letter .even) j) v h l = 0)
    (hcup : ∀ (l' : J₀) ℓ y x, plainML (.lineCup ℓ) l' y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l'))
    (ys xs : List (Fin sd)) (hy : ys.length = 2 * (ρ.words w).length + 2) (hx : xs.length = 2) :
    kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l) ys xs =
      blockGate ρ lineR crd frRL plainML cL w t refs l ys xs *
        (1 * posVal (BlockCond crd (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) (blockCodes ρ lineR cL w l))
          (blockPos crd (2 * (ρ.words w).length)) (Mg (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1))
          ys xs) := by
  obtain ⟨x₀, x₁, rfl⟩ := list_eq_of_length_two hx
  by_cases hc : ys.take (2 * (ρ.words w).length) = blockCodes ρ lineR cL w l
  · have hys : ys = blockCodes ρ lineR cL w l ++ ys.drop (2 * (ρ.words w).length) := by
      conv_lhs => rw [← List.take_append_drop (2 * (ρ.words w).length) ys]
      rw [hc]
    obtain ⟨a₀, a₁, ha⟩ := list_eq_of_length_two (l := ys.drop (2 * (ρ.words w).length))
      (by rw [List.length_drop, hy]; omega)
    rw [ha] at hys
    subst hys
    have hg : (blockCodes ρ lineR cL w l ++ [a₀, a₁]).take (2 * (ρ.words w).length) = blockCodes ρ lineR cL w l := by
      rw [← length_blockCodes ρ lineR cL w l, List.take_left']
      rfl
    have hx : ∀ (j : Fin 4) (z : Fin sd), rdDiag crd frRL (.gradeReader (ρ.letter .even) j)
        (refConfig (List.ofFn t, List.ofFn t) refs).1 l z ≠ 0 →
        ∃ μ, z = crd (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1, μ) := by
      intro j z hz
      obtain ⟨g, μ, rfl, hF⟩ := exists_of_readerL_diag_ne crd hz
      by_cases hg : g = tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1
      · exact ⟨μ, by rw [hg]⟩
      · exact absurd (by rw [hRA j _ g hg, Matrix.zero_apply]) hF
    have key := block_val_posVal crd (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1)
      (blockCodes ρ lineR cL w l) Mg
      (blockCupVal ρ lineR plainML cL w l *
        (rdDiag crd frRL (.gradeReader (ρ.letter .even) ⟨0, by norm_num⟩) (refConfig (List.ofFn t, List.ofFn t) refs).1
            l x₀ *
          rdDiag crd frRL (.gradeReader (ρ.letter .even) ⟨1, by norm_num⟩) (refConfig (List.ofFn t, List.ofFn t) refs).1
            l x₁)) a₀ a₁ x₀ x₁ fun hG => by
        simp only [ne_eq, mul_eq_zero, not_or] at hG
        exact ⟨hx _ _ hG.2.1, hx _ _ hG.2.2⟩
    rw [length_blockCodes ρ lineR cL w l] at key
    rw [blockProgram_kern_codes ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l hRd, hPl, hPl]
    unfold blockGate
    rw [ite_eq_left hg]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← key]
    ring
  · rw [blockProgram_kern_eq_zero ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l hcup ys _ hc]
    unfold blockGate
    rw [ite_eq_right hc, zero_mul, zero_mul]

/-- **A nonzero entry of the program of a collected block** with an input of two strands has a nonzero gate and a
nonzero value of its letters at their positions. -/
theorem blockProgram_kern_ne [NeZero n] (w : W) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (Mg : G → Fin 2 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : ∀ j, plainML (.blockA (ρ.coupon (.block w)) j) l = gradedL crd (blockL id fun h => Mg h j))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hRA : ∀ (j : Fin 4) v h, h ≠ tagTr v → frRL (.gradeReader (ρ.letter .even) j) v h l = 0)
    (hcup : ∀ (l' : J₀) ℓ y x, plainML (.lineCup ℓ) l' y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l'))
    (ys xs : List (Fin sd)) (hx : xs.length = 2)
    (hk : κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l) ys xs) ≠ 0) :
    blockGate ρ lineR crd frRL plainML cL w t refs l ys xs ≠ 0 ∧
      posVal (BlockCond crd (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) (blockCodes ρ lineR cL w l))
        (blockPos crd (2 * (ρ.words w).length)) (Mg (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1)) ys xs ≠
          0 := by
  have hk' := (map_ne_zero κ).1 hk
  obtain ⟨v, hv, hvl⟩ := blockProgram_kern_split ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l hcup ys xs
    hk'
  have hy : ys.length = 2 * (ρ.words w).length + 2 := by
    rw [hv, List.length_append, length_blockCodes, hvl, hx]
  rw [blockProgram_kern_eq_posVal ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l Mg hPl hRd hRA hcup ys xs hy
    hx] at hk'
  exact ⟨left_ne_zero_of_mul hk', right_ne_zero_of_mul (right_ne_zero_of_mul hk')⟩

/-- **The form of a collected block from letters read off the union of its blocks by keys** (Lemma 17.27): its
letters keep the transitions with matrices `Mg` of the label and the grade (`hPl`), read off by keys from the union
`U` of the blocks of the grade (`hlet`), the column letter the carrier, at which the nonzero entries of the union are
keyed on the strand lists the gate admits (`hkey`); the readers it reads are diagonal (`hRd`,
`PlainRd`), the grade readers of `A` vanish off the transition of the tag (`hRA`) and the cups of its lines admit only
the strands of the lines (`hcup`); the fibre block at the tags is the gate times the union where the law holds
(`hblk`). -/
theorem block_lformP_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (w : W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Mg : J₀ → G → Fin 2 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : ∀ l j, plainML (.blockA (ρ.coupon (.block w)) j) l = gradedL crd (blockL id fun h => Mg l h j))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hRA : ∀ (l' : J₀) (j : Fin 4) v h, h ≠ tagTr v → frRL (.gradeReader (ρ.letter .even) j) v h l' = 0)
    (hcup : ∀ (l' : J₀) ℓ y x, plainML (.lineCup ℓ) l' y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l'))
    (U : J₀ → G →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))) ℂ)
    (hlet : ∀ l g, Mg l g = keyLetters κ (blockPos crd (2 * (ρ.words w).length)) 1 (fun o i => U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      BlockCond crd g (blockCodes ρ lineR cL w l) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hkey : ∀ (t : Fin kt → Fin d) l, KeyedOn (· = 1) (blockPos crd (2 * (ρ.words w).length))
      (fun o i => U l (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))
      (fun ys xs => blockGate ρ lineR crd frRL plainML cL w t refs l ys xs ≠ 0))
    (hincl : ∀ l g o i, ∃ c', κ c' = U l g o i)
    (hblk : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) p = some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) t p o i =
          κ (blockGate ρ lineR crd frRL plainML cL w t refs (p 0)
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) *
            U (p 0) (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) o i)
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) p = some q →
      ∀ o i, U (p 0) (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) o i ≠ 0 →
        LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))), EndsAgree p q →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) t p o i = 0) :
    LFormP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) (kt := kt) Fr legs idx Ψ := by
  refine lformP_of_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
    (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) Fr tup hB htotL legs idx Ψ 1
    (fun l g => BlockCond crd g (blockCodes ρ lineR cL w l)) (blockPos crd (2 * (ρ.words w).length)) Mg
    (fun t => tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1)
    (fun t l ys xs => blockGate ρ lineR crd frRL plainML cL w t refs l ys xs)
    (fun _ _ => 1) (fun _ _ => one_mul 1) ?_ U (fun l g => by rw [hlet l g]; simp only [map_one, one_mul])
    (fun l g ys xs ys' xs' h h' hp => blockPos_det crd g _ ys xs ys' xs' h h'
      (by rw [length_blockCodes]; exact hp)) hpat (fun t l => by simp only [map_one, one_mul]; exact hkey t l) hincl
    (fun t p q hl o i ho hi => by rw [hblk t p q hl o i ho hi]) hfit hlaw
  intro t l o i
  rw [atomMatAtP_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.block w) t refs l]
  refine blockProgram_kern_eq_posVal ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l (Mg l) (hPl l) hRd
    (hRA l) hcup _ _ ?_ ?_
  · have h2 : ∀ L : List (LineLetter N),
        (L.map fun ℓ => sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ))).sum = 2 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih =>
        rw [List.map_cons, List.sum_cons, ih, sOf_ofLine, List.length_cons]
        ring
    rw [length_toListS, block_output ρ w, strandLen, List.map_append, List.map_map, List.sum_append,
      show (sOf ρ ∘ fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) =
        fun ℓ => sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)) from rfl, h2]
    simp [sOf_even]
  · rw [length_toListS, block_input ρ w]
    simp [strandLen, sOf_even]

/-- **The output condition of a collected block from letters read off the union of its blocks by keys**: when the
nonzero entries of the union have the output `A` in the supports at the end labels of the input (`hAo`), so do the
nonzero entries of the program. -/
theorem block_out_of_keys [NeZero n] (w : W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (Mg : J₀ → G → Fin 2 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : ∀ l j, plainML (.blockA (ρ.coupon (.block w)) j) l = gradedL crd (blockL id fun h => Mg l h j))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hRA : ∀ (l' : J₀) (j : Fin 4) v h, h ≠ tagTr v → frRL (.gradeReader (ρ.letter .even) j) v h l' = 0)
    (hcup : ∀ (l' : J₀) ℓ y x, plainML (.lineCup ℓ) l' y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l'))
    (U : J₀ → G →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))) ℂ)
    (hlet : ∀ l g, Mg l g = keyLetters κ (blockPos crd (2 * (ρ.words w).length)) 1 (fun o i => U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      BlockCond crd g (blockCodes ρ lineR cL w l) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hkey : ∀ (t : Fin kt → Fin d) l, KeyedOn (· = 1) (blockPos crd (2 * (ρ.words w).length))
      (fun o i => U l (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))
      (fun ys xs => blockGate ρ lineR crd frRL plainML cL w t refs l ys xs ≠ 0))
    (hAo : ∀ l g o i, U l g o i ≠ 0 → ∀ ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n,
      toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) =
        blockCodes ρ lineR cL w l ++ digits (sOf ρ) (ρ.letter .even) (trCoord crd g ι') →
      Fr.sp (ρ.letter .even) l (g • l) g ι') :
    ∀ (t : Fin kt → Fin d) (l : J₀) (ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n) (xs : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l)
        ((pairsFrom lineR l (ρ.words w)).flatMap
            (fun p => digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine p.1)) (cL p.1 p.2)) ++
          digits (sOf ρ) (ρ.letter .even) (trCoord crd (cfgTr tagTr t refs).1 ι')) xs) ≠ 0 →
      Fr.sp (ρ.letter .even) l ((cfgTr tagTr t refs).1 • l) (cfgTr tagTr t refs).1 ι' := by
  intro t l ι' xs hk
  have hk' := (map_ne_zero κ).1 hk
  obtain ⟨v, hv, hvl⟩ := blockProgram_kern_split ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l hcup _ xs hk'
  have hv' := List.append_cancel_left hv
  have hx : xs.length = 2 := by rw [← hvl, ← hv', length_digits, sOf_even]
  obtain ⟨hg, hpv⟩ := blockProgram_kern_ne ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l (Mg l) (hPl l)
    hRd (hRA l) hcup _ xs hx hk
  rw [hlet] at hpv
  obtain ⟨o, i, hne, hy, -⟩ := exists_of_posVal_ne_keyedOn κ
    (fun ys xs ys' xs' h h' hp => blockPos_det crd _ _ ys xs ys' xs' h h'
      (by rw [length_blockCodes]; exact hp)) (hpat l _) (hkey t l) hg hpv
  exact hAo l _ o i hne ι' hy

/-- **The input condition of a collected block from letters read off the union of its blocks by keys**: when the
nonzero entries of the union have the input `A` in the supports at its labels (`hAi`), so do the nonzero entries of the
program. -/
theorem block_kill_of_keys [NeZero n] (w : W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (Mg : J₀ → G → Fin 2 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : ∀ l j, plainML (.blockA (ρ.coupon (.block w)) j) l = gradedL crd (blockL id fun h => Mg l h j))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hRA : ∀ (l' : J₀) (j : Fin 4) v h, h ≠ tagTr v → frRL (.gradeReader (ρ.letter .even) j) v h l' = 0)
    (hcup : ∀ (l' : J₀) ℓ y x, plainML (.lineCup ℓ) l' y x ≠ 0 →
      [x, y] = digits (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)) (cL ℓ l'))
    (U : J₀ → G →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))) ℂ)
    (hlet : ∀ l g, Mg l g = keyLetters κ (blockPos crd (2 * (ρ.words w).length)) 1 (fun o i => U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      BlockCond crd g (blockCodes ρ lineR cL w l) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hkey : ∀ (t : Fin kt → Fin d) l, KeyedOn (· = 1) (blockPos crd (2 * (ρ.words w).length))
      (fun o i => U l (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))
      (fun ys xs => blockGate ρ lineR crd frRL plainML cL w t refs l ys xs ≠ 0))
    (hAi : ∀ l g o i, U l g o i ≠ 0 → ∀ ι : Fin (sOf ρ (ρ.letter .even)) → Fin n,
      toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
        digits (sOf ρ) (ρ.letter .even) (trCoord crd g ι) →
      Fr.sp (ρ.letter .even) l (g • l) g ι) :
    ∀ (t : Fin kt → Fin d) (l : J₀) (ι : Fin (sOf ρ (ρ.letter .even)) → Fin n) (ys : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.block w) t refs l)
        ys (digits (sOf ρ) (ρ.letter .even) (trCoord crd (cfgTr tagTr t refs).1 ι))) ≠ 0 →
      Fr.sp (ρ.letter .even) l ((cfgTr tagTr t refs).1 • l) (cfgTr tagTr t refs).1 ι := by
  intro t l ι ys hk
  obtain ⟨hg, hpv⟩ := blockProgram_kern_ne ρ tagTr lineR trXL crd frL frRL frSh plainML par cL w t refs l (Mg l) (hPl l)
    hRd (hRA l) hcup ys _ (by rw [length_digits, sOf_even]) hk
  rw [hlet] at hpv
  obtain ⟨o, i, hne, -, hx⟩ := exists_of_posVal_ne_keyedOn κ
    (fun ys xs ys' xs' h h' hp => blockPos_det crd _ _ ys xs ys' xs' h h'
      (by rw [length_blockCodes]; exact hp)) (hpat l _) (hkey t l) hg hpv
  exact hAi l _ o i hne ι hx

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
