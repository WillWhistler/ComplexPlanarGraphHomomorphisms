module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpCupsEps
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCupsRel

/-!
# The cells of the bit tables with the cups at the sectors read off the configurations

Lemma 17.27 (a relaxed cup bends a reference, `J(g, i) = (g⁻¹, i)`; the cup of `A` is the coproduct
of a unit), Lemma 17.27 (on the corners of `A` the sign `(-1)^{σ c}` of the corner twist),
Lemma 17.26 (the keys read the tags of the
references; the tags and labels, hence the sectors, are fixed before the bits are summed).

The cup of a letter is read at the sector of its letter leg. Labels alone do not fix that sector (a stabilizer of a
label may be nontrivial); the sector is the one of the grade of the reference the cup bends, which the code reads
through the configuration of its references. So the cell of a cup reads the configuration and the outer labels of its
code (`bitFwdCellC`, `bitCellC`), and the index of a code at the sectors is read there too (`qIdxC`, `qIdxCode`): the
sector `gC` of the cup at its configuration and labels, and a fixed index `eC` of every coded coupon. When the bit
parts of the indexed atoms have the local forms of the coupon cells (`hBs`), the law of an atom accepts its path
according to the configuration (`hacc`) and the bit parts of the cups at the sector read by the cell have the local
forms of the cup cells (`hcupB`), the bit part of every good indexed code at its index read off the configuration has
the local form of its cell (`qLocalForm_qBtCEC`). The cup cells at the sectors of the legs of the cups (`cupTε`) are
such cells, with the sector of the letter leg read by the cell (`hcupB_cupCellε`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace Ribbon

section Cells

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {kt : ℕ} {μ : Fin Tb.letters → ℕ} (nb : Fin Tb.letters → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  (ι : L.K) (σ : L.K →+* L.K)
  (fwd : Fin (withReaders Tb.signature).coupons → Config D → J₀ → J₀ → QLocal)
  (acc : ∀ k : Fin (withReaders Tb.signature).coupons, Config D → Path J₀ ((withReaders Tb.signature).input k) → Prop)
  (cupTC : Fin Tb.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c)

open Classical in
/-- **The forward cell of the bit tables with the cups read off the configurations**: for a coupon kind, the table of
the atom at the configuration and the outer labels of the path from the label of the left face and the first two
inputs where the law accepts it, that table with a row without solutions elsewhere; for the cup of a letter its cell
at the configuration and the outer labels. -/
def bitFwdCellC (i : Fin ((withReaders Tb.signature).coupons + Tb.letters)) (τ : Config D) (l : J₀)
    (v₀ v₁ : LabVal D (1 + 2 * N)) : QLocal :=
  Fin.addCases (motive := fun _ => QLocal)
    (fun k => if acc k τ (wiresPath (tagSteps tagTr) (codeTrOf lineR) l
        ([v₀, v₁].take ((withReaders Tb.signature).input k).length)) then
      fwd k τ l (endLabel2 tagTr lineR ((withReaders Tb.signature).input k).length l v₀ v₁)
      else contraLocal (fwd k τ l (endLabel2 tagTr lineR ((withReaders Tb.signature).input k).length l v₀ v₁)))
    (fun a' => cupTC a' τ l v₀ v₁) i

/-- **The cell of the bit tables with the cups read off the configurations**: the forward cell, reflected for a
reflected code. -/
def bitCellC : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal :=
  qCellOf nb (fun i => (qCodeWords ρ (false, i)).1) (fun i => (qCodeWords ρ (false, i)).2)
    (bitFwdCellC tagTr lineR fwd acc cupTC)

variable {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)]
  (eC : ∀ (k : Fin (withReaders Tb.signature).coupons) (r : TagRefs), E (k, r))
  (gC : Fin Tb.letters → Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → Fin 2)

/-- **The index of a code read off the configuration and the outer labels of its references**: the fixed index of a
coded coupon, the sector read by the cell of a cup. -/
def qIdxC (z : List (Fin D) × List (Fin D)) (x : J₀) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters))
    (rs : TagRefsL (1 + 2 * N)) : qIdxE E rs i :=
  Fin.addCases (motive := fun i => qIdxE E rs i)
    (fun k => cast (qIdxE_coupon E rs k).symm (eC k rs.1))
    (fun a' => cast (qIdxE_cup E rs a').symm (gC a' (refConfigL z rs).1
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL z rs).2.1)
      ((refConfigL z rs).2.2.getD 0 labDflt) ((refConfigL z rs).2.2.getD 1 labDflt))) i

/-- **The index of a code read off its configuration.** -/
abbrev qIdxCode (z : List (Fin D) × List (Fin D)) (x : J₀)
    (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) : qCodeIdx E o :=
  qIdxC tagTr lineR eC gC z x o.2.1 o.2.2

variable (BsE : (Fin kt → Fin D) → ∀ pa : Σ a : RefAtom (withReaders Tb.signature), E a,
    Path J₀ ((withReaders Tb.signature).input pa.1.1) → Path J₀ ((withReaders Tb.signature).output pa.1.1) → Fin 2 →
    Matrix (WordIdx μ ((withReaders Tb.signature).output pa.1.1)) (WordIdx μ ((withReaders Tb.signature).input pa.1.1))
      L.K)
  (cBsE : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 → Fin 2 →
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin Tb.letters))) L.K)
  (hBs : ∀ t (a : RefAtom (withReaders Tb.signature)) (e : E a) p q,
    QLocalForm nb bx ι (fun τ => BsE t ⟨a, e⟩ p q τ) (fwd a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) (p 0)
      (p (Fin.last ((withReaders Tb.signature).input a.1).length))))
  (hacc : ∀ (t : Fin kt → Fin D) k r p,
    (fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (k, r) p).isSome ↔
    acc k (refConfig (List.ofFn t, List.ofFn t) r) p)
  (hcupB : ∀ a' τc l (v₀ v₁ : LabVal D (1 + 2 * N)) p q,
    QLocalForm nb bx ι (fun τ => qCupBase ρ (fun x l' m => cBsE x l' m (gC a' τc l v₀ v₁) τ) a' p q)
      (cupTC a' τc l v₀ v₁))

include hBs hacc hcupB hcoup in
/-- **The bit part of an unreflected good indexed code at its index read off the configuration has the local form of
its cell.** -/
theorem qLocalForm_qLocGenEC (a b : Fin kt → Fin D) (x : J₀)
    (i : Fin ((withReaders Tb.signature).coupons + Tb.letters)) (rs : TagRefsL (1 + 2 * N))
    (hg : CodeGood (T := Tb) (N := N) ((false, i, rs) :
      QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) :
    QLocalForm nb bx ι
      (fun τ => qLocGenE ρ roleOf tagTr lineR (fun t pa p q => BsE t pa p q τ) (fun x l m g => cBsE x l m g τ)
        a b x i rs (qIdxC tagTr lineR eC gC (List.ofFn a, List.ofFn b) x i rs))
      (bitFwdCellC tagTr lineR fwd acc cupTC i (refConfigL (List.ofFn a, List.ofFn b) rs).1
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL (List.ofFn a, List.ofFn b) rs).2.1)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 0 labDflt)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 1 labDflt)) := by
  classical
  induction i using Fin.addCases with
  | left k =>
    obtain ⟨⟨h1, h2⟩, hl⟩ := hg k rfl
    have hc : (refConfigL (List.ofFn a, List.ofFn b) rs).1 =
        refConfig (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a)) rs.1 :=
      refConfig_cond a b rs.1 h1 h2
    have hin : (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))) =
        [(refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 0 labDflt,
          (refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 1 labDflt].take
            ((withReaders Tb.signature).input k).length := by
      have hm : (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))).length =
          ((withReaders Tb.signature).input k).length := by rw [List.length_map]; exact hl
      have h2' : (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))).length ≤ 2 := by
        rw [hm]
        exact coupon_input_le_two ρ roleOf hcoup k
      conv_lhs => rw [take_getD2 labDflt _ h2']
      rw [hm]
      rfl
    unfold qLocGenE bitFwdCellC
    simp only [Fin.addCases_left]
    refine qLocalForm_castMatW nb bx ι _ _ ?_
    rw [hc, ← hin]
    have hp0 : (wiresPath (tagSteps tagTr) (codeTrOf lineR)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
        (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))) (w := (withReaders Tb.signature).input k)) 0 =
        wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL (List.ofFn a, List.ofFn b) rs).2.1 := by
      simp [wiresPath, refConfigL]
    have hpl : (wiresPath (tagSteps tagTr) (codeTrOf lineR)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
        (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))) (w := (withReaders Tb.signature).input k))
        (Fin.last ((withReaders Tb.signature).input k).length) =
        endLabel2 tagTr lineR ((withReaders Tb.signature).input k).length
          (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL (List.ofFn a, List.ofFn b) rs).2.1)
          ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 0 labDflt)
          ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 1 labDflt) := by
      rw [endLabel2, ← hin]
      simp only [wiresPath, Fin.val_last]
      rw [List.take_of_length_le (by rw [List.length_map, hl])]
      rfl
    split_ifs with hA
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((hacc _ k rs.1 _).mpr hA)
      have hq' : fibreLawP lineR (tagSteps tagTr) ρ roleOf
          (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a)) (k, rs.1)
          (wiresPath (tagSteps tagTr) (codeTrOf lineR)
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
            (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))) = some q := hq
      simp only [hq']
      have hB := fun e => hBs (cond rs.1.1.1 b a) (k, rs.1) e (wiresPath (tagSteps tagTr) (codeTrOf lineR)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
        (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))) q
      simp only [hp0, hpl] at hB
      exact hB _
    · have hn : fibreLawP lineR (tagSteps tagTr) ρ roleOf
          (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a)) (k, rs.1)
          (wiresPath (tagSteps tagTr) (codeTrOf lineR)
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
            (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))) = none := by
        rcases h : fibreLawP lineR (tagSteps tagTr) ρ roleOf
          (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a)) (k, rs.1)
          (wiresPath (tagSteps tagTr) (codeTrOf lineR)
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
            (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))) with _ | q
        · rfl
        · exact absurd ((hacc _ k rs.1 _).mp (Option.isSome_iff_exists.mpr ⟨q, h⟩)) hA
      simp only [hn]
      exact qLocalForm_zero nb bx ι _
  | right a' =>
    unfold qLocGenE bitFwdCellC qIdxC
    simp only [Fin.addCases_right, cast_cast, cast_eq]
    exact qLocalForm_castMatW nb bx ι _ _ (hcupB a' _ _ _ _ _ _)

include hBs hacc hcupB hcoup in
/-- **The bit part of every good indexed code at its index read off the configuration has the local form of its
cell** (`hB` of the label data), the reflected codes by the reflected tables (Lemma 17.27: the conjugate phase of the
forward entry). -/
theorem qLocalForm_qBtCEC (hι : ι ^ 2 = -1) (hσ : σ ι = -ι) (a b : Fin kt → Fin D) (x : J₀)
    (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (hg : CodeGood (T := Tb) (N := N) o) :
    QLocalForm nb bx ι
      (qBtCE ρ roleOf tagTr lineR σ BsE cBsE a b x ⟨o, qIdxCode tagTr lineR eC gC (List.ofFn a, List.ofFn b) x o⟩)
      (qTabQ (tagSteps tagTr) (codeTrOf lineR) (bitCellC ρ tagTr lineR nb fwd acc cupTC) x (List.ofFn a, List.ofFn b)
        o) := by
  obtain ⟨_ | _, i, rs⟩ := o
  · rw [bitCellC, qTabQ_qCellOf_false]
    exact qLocalForm_qLocGenEC ρ roleOf tagTr lineR nb bx ι fwd acc cupTC hcoup eC gC BsE cBsE hBs hacc hcupB a b x i
      rs hg
  · rw [bitCellC, qTabQ_qCellOf_true]
    have hf := qLocalForm_qLocGenEC ρ roleOf tagTr lineR nb bx ι fwd acc cupTC hcoup eC gC BsE cBsE hBs hacc hcupB a b
      x i rs (codeGood_of_snd rfl hg)
    exact hf.reflect hι σ hσ

end Cells

section CupCells

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) [NeZero T.letters]
  {μ : Fin T.letters → ℕ} (nb : Fin T.letters → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  (hnb : ∀ x, nb x = if μ x = 2 then 1 else 0)
  (hbxv : ∀ x (t : Fin (μ x)) (k : Fin (nb x)), bx x t k = fin2 t.val) (hμ : ∀ x, μ x = 1 ∨ μ x = 2)
  (κ : Lp.K →+* ℂ) (ι : Lp.K) (hκι : κ ι = Complex.I) [DecidablePred (QIsX ρ)]
  {D : ℕ} {J₀ : Type}
  (εCup : ∀ a' : Fin T.letters, Config D → J₀ → LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) →
    SecW ρ [qDualLetter ρ a', a'] [])

/-- **The cell of the cup of a letter at the sectors of its legs read off the configuration and the outer labels.** -/
abbrev cupTε (a' : Fin T.letters) (τc : Config D) (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) : QLocal :=
  cupCellε ρ nb a' (εCup a' τc l v₀ v₁)

/-- **The sector of the letter leg of a cup read off the configuration and the outer labels.** -/
abbrev cupSecC (a' : Fin T.letters) (τc : Config D) (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) : Fin 2 :=
  secOut ρ _ _ (εCup a' τc l v₀ v₁) 1

include hnb hbxv hμ hκι in
/-- **The bit parts of the relaxed cups at the sector read by the cell have the local forms of the cup cells at the
sectors** (the hypothesis `hcupB` with the cups read off the configurations). -/
theorem hcupB_cupCellε (a' : Fin T.letters) (τc : Config D) (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N))
    (p : Path J₀ ([] : List (Fin T.letters))) (q : Path J₀ [qDualLetter ρ a', a']) :
    QLocalForm nb bx ι
      (fun τ => qCupBase ρ (fun x (_ _ : J₀) => qRelBtε ρ μ (K := Lp.K) x (cupSecC ρ εCup a' τc l v₀ v₁) τ) a' p q)
      (cupTε ρ nb εCup a' τc l v₀ v₁) :=
  qLocalForm_qRelBtε ρ nb bx hnb hbxv hμ κ ι hκι a' (εCup a' τc l v₀ v₁) p q

end CupCells

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
