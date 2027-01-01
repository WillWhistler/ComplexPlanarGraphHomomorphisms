module

public import SymPlGH.Decision.Compile.Bal.OrdPal.ReplicaGen
public import SymPlGH.Decision.Compile.Bal.OrdPal.RowLayout
public import SymPlGH.Evaluation.Frames.FrameGram
public import SymPlGH.Decision.Compile.Bal.TowerDecode
public import SymPlGH.Decision.Compile.Bal.SkelExt
public import SymPlGH.Decision.Compile.Bal.OrdinaryCut
public import SymPlGH.Decision.Compile.Bal.OrdPal.RowMats

/-!
# The realized layer of the ordinary table at a range of the corner

Section 43: each letter is represented by an isometry `ι` into a word on an alphabet of
carriers with coordinate duals, and under these charts the ambient
matrix of `f:U→V` is `I_V f I_U^*`.

The realized layer of an ordinary literal table (`OrdRealTable`) lists generators of the realized category with the
code of the letter `A`, its encoding `j_A`, a left inverse of the encoding of `A A`, and, for every row of the table
and for the cup of `A` and `J J^†`, a listed generator reading as its coefficient on the encodings.

* **From read generators** (`ordRealTable_of_reads`): over any realized category, generators between the words
  `L^n` of one letter, one for every row from the word of its leaf to the word of the row and one each for the cup
  and `J J^†`, which read as their matrices on the encodings of the copies of the code of `L`, form a realized layer
  with the code of `L`; the generators are listed row by row and then the cup and the projection.
* **At a range of the corner over one summand** (`exists_ordRealTable`): at the corner of a central unit
  component of the frame ambient, generated matrices passing the cut crossing are realized by generators on the words
  in `L` (`frame_genRead`); the encoding is `towerWordJ` (boxed in the sizes of `L`, `towerWordJ_boxed`) and the
  decoding `towerWordDec` (a left inverse by `frame_dec_inv`).
* **At the compressed strand of the replica** (`replica_ordRealTable`): at a central unit component of `Tc` at the
  frame ambient of the replica, the compressed strand lies over one summand with the identity projection and the
  strand word (`replica_strand_single`, `replica_strand_under_p`, `replica_strand_word`), its realized projections
  are left multiplication by the projection of the link (`cmp_towerR_map_real`, `map_cornerUnder_cmp`), and generated
  matrices natural for the aggregate detector of the replica lift pass the cut crossing
  (`replica_cutMat_of_natural`); so the natural generated matrices of the rows, the cup of `A` and `J J^†` give the
  realized layer of the table at the strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.FrameCat SymPlGH.Evaluation.Structural
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- The letter codes of the letter codes of a word are its letter codes. -/
theorem olc_olc (l : List ℕ) : olc (olc l) = olc l := by
  unfold olc
  split_ifs with h1 h2 <;> simp_all

/-- The length of a mapped list followed by two entries. -/
theorem length_map_append_two {α β : Type*} (l : List α) (f : α → β) (a b : β) :
    (l.map f ++ [a, b]).length = l.length + 2 := by
  simp

/-- The entry at the position of a member of a mapped list followed by two entries is its image. -/
theorem getD_map_append_two_idxOf {α β : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α} (hx : x ∈ l)
    (f : α → β) (a b d : β) : (l.map f ++ [a, b]).getD (l.idxOf x) d = f x := by
  have hi := List.idxOf_lt_length_iff.mpr hx
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hi), List.getElem_map,
    List.getElem_idxOf hi]

/-- The entry after a mapped list is the first of the two entries that follow it. -/
theorem getD_map_append_two_length {α β : Type*} (l : List α) (f : α → β) (a b d : β) :
    (l.map f ++ [a, b]).getD l.length d = a := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

/-- The second entry after a mapped list is the second of the two entries that follow it. -/
theorem getD_map_append_two_length_succ {α β : Type*} (l : List α) (f : α → β) (a b d : β) :
    (l.map f ++ [a, b]).getD (l.length + 1) d = b := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0) (iA : κ)

/-- The generator of a map between the words `L^n` and `L^m`. -/
def wordGen {n m : ℕ} (g : real (gl R D) (lwA (.inr iA) n) ⟶ real (gl R D) (lwA (.inr iA) m)) :
    Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y :=
  ⟨lwA (.inr iA) n, lwA (.inr iA) m, g⟩

/-- **The realized layer of an ordinary table from read generators** (for Theorem 43.9): for generators between
the words `L^n` of one letter `L` of code `a`, for every row from the word of its leaf to the word of the row, for
the cup of `A` and for `J J^†`, which read as their matrices on the encodings `encV` of the copies of `a` (in the
sizes of the balanced words), an encoding `j_A` boxed in the sizes of `L`, and a left inverse `ℓ` of the encoding of
`L L`, the generators listed row by row and then the cup and the projection form a realized layer of the table. -/
theorem ordRealTable_of_readsAt {c : SheetCode} {L : List ℝ} (T : OrdLitTableAt pf c L) (jA dec : FM)
    (gR : (ρ : ORow) → real (gl R D) (lwA (.inr iA) (T.len (T.leaf ρ))) ⟶
      real (gl R D) (lwA (.inr iA) (rowLen T.len ρ)))
    (Mr : ORow → FM) (hMr : ∀ ρ ∈ oRowsAt pf c T.nl, Mr ρ = T.coef ρ)
    (hgR : ∀ ρ ∈ oRowsAt pf c T.nl,
      fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) (rowLen T.len ρ))).word))
          (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) (T.len (T.leaf ρ)))).word))
          (repSz (qOfAt pf c) (T.len (T.leaf ρ)) (lcode (bimE G R D z) (.inr iA) + 1)) (bimRead G hz (gR ρ))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c)
            (List.replicate (T.len (T.leaf ρ)) (lcode (bimE G R D z) (.inr iA) + 1))) =
        fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) (rowLen T.len ρ))).word))
          (repSz (qOfAt pf c) (rowLen T.len ρ) (lcode (bimE G R D z) (.inr iA) + 1))
          (repSz (qOfAt pf c) (T.len (T.leaf ρ)) (lcode (bimE G R D z) (.inr iA) + 1))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c)
            (List.replicate (rowLen T.len ρ) (lcode (bimE G R D z) (.inr iA) + 1))) (Mr ρ))
    (hgR' : ∀ ρ ∈ oRowsAt pf c T.nl,
      fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) (T.len (T.leaf ρ)))).word))
          (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) (rowLen T.len ρ))).word))
          (repSz (qOfAt pf c) (rowLen T.len ρ) (lcode (bimE G R D z) (.inr iA) + 1))
          (fadj (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) (rowLen T.len ρ))).word))
            (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) (T.len (T.leaf ρ)))).word))
            (bimRead G hz (gR ρ)))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c)
            (List.replicate (rowLen T.len ρ) (lcode (bimE G R D z) (.inr iA) + 1))) =
        fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) (T.len (T.leaf ρ)))).word))
          (repSz (qOfAt pf c) (T.len (T.leaf ρ)) (lcode (bimE G R D z) (.inr iA) + 1))
          (repSz (qOfAt pf c) (rowLen T.len ρ) (lcode (bimE G R D z) (.inr iA) + 1))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c)
            (List.replicate (T.len (T.leaf ρ)) (lcode (bimE G R D z) (.inr iA) + 1)))
          (fadj (repSz (qOfAt pf c) (rowLen T.len ρ) (lcode (bimE G R D z) (.inr iA) + 1))
            (repSz (qOfAt pf c) (T.len (T.leaf ρ)) (lcode (bimE G R D z) (.inr iA) + 1)) (Mr ρ)))
    (gc : real (gl R D) (lwA (.inr iA) 0) ⟶ real (gl R D) (lwA (.inr iA) 2)) (Mc : FM) (hMc : Mc = palValAt pf c L 12)
    (hc1 : fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
          (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 0)).word))
          (repSz (qOfAt pf c) 0 (lcode (bimE G R D z) (.inr iA) + 1)) (bimRead G hz gc)
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate 0 (lcode (bimE G R D z) (.inr iA) + 1))) =
        fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
          (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
          (repSz (qOfAt pf c) 0 (lcode (bimE G R D z) (.inr iA) + 1))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate 2 (lcode (bimE G R D z) (.inr iA) + 1))) Mc)
    (hc2 : fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 0)).word))
          (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
          (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
          (fadj (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
            (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 0)).word)) (bimRead G hz gc))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate 2 (lcode (bimE G R D z) (.inr iA) + 1))) =
        fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 0)).word))
          (repSz (qOfAt pf c) 0 (lcode (bimE G R D z) (.inr iA) + 1))
          (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate 0 (lcode (bimE G R D z) (.inr iA) + 1)))
          (fadj (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
            (repSz (qOfAt pf c) 0 (lcode (bimE G R D z) (.inr iA) + 1)) Mc))
    (gp : real (gl R D) (lwA (.inr iA) 2) ⟶ real (gl R D) (lwA (.inr iA) 2)) (Mp : FM)
    (hMp : Mp = fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J))
    (hp1 : fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
          (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
          (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1)) (bimRead G hz gp)
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate 2 (lcode (bimE G R D z) (.inr iA) + 1))) =
        fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
          (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
          (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate 2 (lcode (bimE G R D z) (.inr iA) + 1))) Mp)
    (hp2 : fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
          (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
          (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
          (fadj (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
            (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word)) (bimRead G hz gp))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate 2 (lcode (bimE G R D z) (.inr iA) + 1))) =
        fmul (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 2)).word))
          (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
          (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
          (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate 2 (lcode (bimE G R D z) (.inr iA) + 1)))
          (fadj (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1))
            (repSz (qOfAt pf c) 2 (lcode (bimE G R D z) (.inr iA) + 1)) Mp))
    (hjA : Boxed (szL (bimBal G R D hz).dimU (wflatU (bimP G R D z (lwA (.inr iA) 1)).word))
      (repSz (qOfAt pf c) 1 (lcode (bimE G R D z) (.inr iA) + 1)) jA)
    (hdec : fmul (qOfAt pf c * qOfAt pf c) (fsz G R D hz [lcode (bimE G R D z) (.inr iA) + 1, lcode (bimE G R D z) (.inr iA) + 1])
      (qOfAt pf c * qOfAt pf c) dec (encV G R D hz (fun _ => jA) (fun _ => qOfAt pf c)
        [lcode (bimE G R D z) (.inr iA) + 1, lcode (bimE G R D z) (.inr iA) + 1]) = fid (qOfAt pf c * qOfAt pf c)) :
    ∃ (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
      (RT : OrdRealTableAt pf G R D hz T Gs),
      RT.codeA = lcode (bimE G R D z) (.inr iA) + 1 ∧ RT.jA = jA ∧ RT.dec = dec ∧
      Gs.length = (oRowsAt pf c T.nl).length + 2 ∧
      ∀ g ∈ Gs, ∃ n m : ℕ, g.1 = lwA (.inr iA) n ∧ g.2.1 = lwA (.inr iA) m ∧
        (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ) := by
  have hlen := length_map_append_two (oRowsAt pf c T.nl) (fun ρ => wordGen R D iA (gR ρ)) (wordGen R D iA gc)
    (wordGen R D iA gp)
  have hget := fun ρ (hρ : ρ ∈ oRowsAt pf c T.nl) => getD_map_append_two_idxOf hρ (fun ρ => wordGen R D iA (gR ρ))
    (wordGen R D iA gc) (wordGen R D iA gp) ⟨.empty, .empty, 0⟩
  have hgetc := getD_map_append_two_length (oRowsAt pf c T.nl) (fun ρ => wordGen R D iA (gR ρ)) (wordGen R D iA gc)
    (wordGen R D iA gp) ⟨.empty, .empty, 0⟩
  have hgetp := getD_map_append_two_length_succ (oRowsAt pf c T.nl) (fun ρ => wordGen R D iA (gR ρ)) (wordGen R D iA gc)
    (wordGen R D iA gp) ⟨.empty, .empty, 0⟩
  refine ⟨(oRowsAt pf c T.nl).map (fun ρ => wordGen R D iA (gR ρ)) ++ [wordGen R D iA gc, wordGen R D iA gp],
    { codeA := lcode (bimE G R D z) (.inr iA) + 1
      jA := jA
      dec := dec
      img := fun ρ => (oRowsAt pf c T.nl).idxOf ρ
      cupG := (oRowsAt pf c T.nl).length
      pG := (oRowsAt pf c T.nl).length + 1
      codeA_pos := Nat.succ_pos _
      codeA_le := gcodes_le_bimDims G R D (z := z) (lwA (.inr iA) 1) _ (by rw [gcodes_lwA]; simp [olc])
      jA_boxed := hjA.mono ((szL_bimP_lwA G R D hz _ 1).trans rfl) ((repSz_pow _ _ _).trans (pow_one _))
      img_lt := fun ρ hρ => by rw [hlen]; exact Nat.lt_add_right 2 (List.idxOf_lt_length_iff.mpr hρ)
      img_src := fun ρ hρ => by
        rw [gSrc, hget ρ hρ]
        exact (congrArg olc (gcodes_lwA _ _ _)).trans (olc_olc _)
      img_tgt := fun ρ hρ => by
        rw [gTgt, hget ρ hρ]
        exact (congrArg olc (gcodes_lwA _ _ _)).trans (olc_olc _)
      cup_lt := by rw [hlen]; omega
      cup_src := by
        rw [gSrc, hgetc]
        exact (congrArg olc (gcodes_lwA _ _ _)).trans (olc_olc _)
      cup_tgt := by
        rw [gTgt, hgetc]
        exact (congrArg olc (gcodes_lwA _ _ _)).trans (olc_olc _)
      p_lt := by rw [hlen]; omega
      p_src := by
        rw [gSrc, hgetp]
        exact (congrArg olc (gcodes_lwA _ _ _)).trans (olc_olc _)
      p_tgt := by
        rw [gTgt, hgetp]
        exact (congrArg olc (gcodes_lwA _ _ _)).trans (olc_olc _)
      intw := fun ρ hρ => by
        have h := hgR ρ hρ
        rw [hMr ρ hρ, szL_bimP_lwA, szL_bimP_lwA, repSz_pow, repSz_pow] at h
        rw [gRead, hget ρ hρ]
        exact h
      intw' := fun ρ hρ => by
        have h := hgR' ρ hρ
        rw [hMr ρ hρ, szL_bimP_lwA, szL_bimP_lwA, repSz_pow, repSz_pow] at h
        rw [gRead, hget ρ hρ]
        exact h
      cup_intw := by
        have h := hc1
        rw [hMc, szL_bimP_lwA, szL_bimP_lwA, repSz_two, repSz_pow, pow_zero] at h
        rw [gRead, hgetc]
        exact h
      cup_intw' := by
        have h := hc2
        rw [hMc, szL_bimP_lwA, szL_bimP_lwA, repSz_two, repSz_pow, pow_zero] at h
        rw [gRead, hgetc]
        exact h
      p_intw := by
        have h := hp1
        rw [hMp, szL_bimP_lwA, repSz_two] at h
        rw [gRead, hgetp]
        exact h
      p_intw' := by
        have h := hp2
        rw [hMp, szL_bimP_lwA, repSz_two] at h
        rw [gRead, hgetp]
        exact h
      dec_inv := hdec }, rfl, rfl, rfl, hlen, ?_⟩
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 h
    exact ⟨_, _, rfl, rfl, Or.inr ⟨ρ, hρ, rfl, rfl⟩⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨0, 2, rfl, rfl, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, rfl, rfl, Or.inl (by norm_num)⟩

end Generic

section TowerBox

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}
  (G : BimFunctor d F) {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR G Z Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)
  {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)]
  (eβ : ∀ X Y : C, β (X ⊗ Y) ≃ β X × β Y) (e0 : Unit ≃ β (𝟙_ C)) {q : ℕ}
  (e1 : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ Fin q)

/-- **The encoding of the letter vanishes outside the sizes of the letter**: `towerWordJ` lives in the sizes of the
balanced word of one copy of the letter and of the literal coordinates of one copy. -/
theorem towerWordJ_boxed (enc : ∀ X : C, Matrix (G.obj X).bim.ι (β X) ℂ)
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0) :
    Boxed (szL (bimBal (cornerFunctor Fo hl).ranges Rm D hz).dimU
        (wflatU (bimP (cornerFunctor Fo hl).ranges Rm D z (lwA (.inr iA) 1)).word))
      (repSz q 1 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1))
      (towerWordJ G Fo hl L idxL D w eβ e0 e1 enc hz) :=
  boxed_matE _ _ _

end TowerBox

section Table

variable {U : FrameCat.Input} {S : Word Unit} {Ξ : Type}
  {Xs : Ξ → DetectorPassage (natRangeDagger (envDetector U S))} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (realization U) (envDetector U S) Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)
  {P : Word.Mat U.F₁.dim S S}

/-- **The projections of the words in a whole compressed object** (`real_cmp_p`), for a range of the corner given as
the compression of a whole object of `Tc`. -/
theorem cmp_real_p (Y : NaturalComponent Xs gens)
    (hL : L = incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pair.cmp o (incl (tcDagger Xs gens) Y))) :
    ∀ W : Word (Bool ⊕ κ),
      cornerProjT (real (fun _ : Bool ⊕ κ => L) W) = (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p := by
  subst hL
  exact real_cmp_p o Y

include hl in
/-- **The realized projections of the words in a whole compressed object are left multiplication by the projection**
at a central unit projection (`towerR_map_cmp_real`), for a range of the corner given as the compression of a whole
object of `Tc`. -/
theorem cmp_towerR_map_real (hc : IsCentralUnit o) (Y : NaturalComponent Xs gens)
    (hL : L = incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pair.cmp o (incl (tcDagger Xs gens) Y))) :
    ∀ W : Word (Bool ⊕ κ), (towerR (realization U) (envDetector U S) Xs gens).map
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.X) hp hV := by
  subst hL
  exact towerR_map_cmp_real (realization U) hl hc Y

/-- **The realized layer of an ordinary literal table at a range of the corner over one summand**
(for Theorem 43.9): for detectors at which generated matrices passing the cut crossing are entries
of maps of the component, a
range `L` of the corner over one summand `A` with the identity projection, a central unit projection, and generated
matrices passing the cut crossing between right-nested powers of `A` whose flat matrices, in the row-major numbers of
the letter numbered by `e1`, are the coefficients of the rows, the cup of `A` and `J J^†`,
the generators of these matrices on the words in `L` form the realized layer of the table, with the code of `L`, the
encoding `towerWordJ` and the decoding `towerWordDec`. -/
theorem exists_ordRealTableAt (hcn : CutNatural Xs gens P) (hc : CentralUnit (tcDagger Xs gens) o)
    [Subsingleton (towerSum Xs gens o L).ι] (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _)
    (hA : word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (hLp : ∀ W : Word (Bool ⊕ κ), (towerR (realization U) (envDetector U S) Xs gens).map
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.X) hp hV)
    (hLq : ∀ W : Word (Bool ⊕ κ),
      cornerProjT (real (fun _ : Bool ⊕ κ => L) W) = (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    (hLπ : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV))
    {c : SheetCode} {Lv : List ℝ} (T : OrdLitTableAt pf c Lv)
    (e1 : Word.Index U.F₁.dim (word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOfAt pf c))
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hrow : ∀ ρ ∈ oRowsAt pf c T.nl, ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
        (canonL (List.replicate (rowLen T.len ρ) ())), f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate (rowLen T.len ρ) ())) ⬝ (P ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate (T.len (T.leaf ρ)) ())) ⬝
          (P ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
            (canonL (List.replicate (T.len (T.leaf ρ)) ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (T.len (T.leaf ρ)) ()))) f = T.coef ρ)
    (hcup : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (P ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 0 ())) ⬝
          (P ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 0 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 0 ()))) f = palValAt pf c Lv 12)
    (hpj : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (P ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝
          (P ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ()))) f =
          fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J)) :
    ∃ (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y))
      (RT : OrdRealTableAt pf (cornerFunctor Fo hl).ranges Rm D hz T Gs),
      RT.codeA = lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1 ∧
      RT.jA = towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL D w
        (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz ∧
      RT.dec = towerWordDec (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL
        D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz
        ((refFrobenius U).τ (Supported.pA hp)) ∧
      Gs.length = (oRowsAt pf c T.nl).length + 2 ∧
      ∀ g ∈ Gs, ∃ n m : ℕ, g.1 = lwA (.inr iA) n ∧ g.2.1 = lwA (.inr iA) m ∧
        (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ) := by
  choose! fR hfR hcutR hmatR using hrow
  have key := fun ρ (hρ : ρ ∈ oRowsAt pf c T.nl) => frame_genRead Fo hl L idxL D w hcn hLB hA hLp hLq hw e1 hz
    (hfR ρ hρ) (hcutR ρ hρ)
  have : ∀ ρ : ORow, Nonempty (real (gl Rm D) (lwA (.inr iA) (T.len (T.leaf ρ))) ⟶
      real (gl Rm D) (lwA (.inr iA) (rowLen T.len ρ))) := fun _ => ⟨0⟩
  choose! gR hgR hgR' using key
  obtain ⟨fc, hfc, hcutc, hmatc⟩ := hcup
  have keyc := frame_genRead Fo hl L idxL D w hcn hLB hA hLp hLq hw e1 hz hfc hcutc
  choose gc hc1 hc2 using keyc
  obtain ⟨fp, hfp, hcutp, hmatp⟩ := hpj
  have keyp := frame_genRead Fo hl L idxL D w hcn hLB hA hLp hLq hw e1 hz hfp hcutp
  choose gp hp1 hp2 using keyp
  exact ordRealTable_of_readsAt pf (cornerFunctor Fo hl).ranges Rm D hz iA T
    (towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL D w
      (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz)
    (towerWordDec (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL
      D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz
      ((refFrobenius U).τ (Supported.pA hp))) gR
    (fun ρ => matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (rowLen T.len ρ) ())))
      (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (T.len (T.leaf ρ)) ()))) (fR ρ))
    hmatR hgR hgR' gc
    (matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
      (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 0 ()))) fc)
    hmatc hc1 hc2 gp
    (matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
      (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ()))) fp)
    hmatp hp1 hp2
    (towerWordJ_boxed (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL D w
      (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz)
    (frame_dec_inv Fo hl L idxL D w e1 hc hz hw hLπ hLR hLB)

/-- `exists_ordRealTableAt` at the period of the procedure. -/
theorem exists_ordRealTable {U : FrameCat.Input} {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (envDetector U S))} {gens : Set (NaturalCat Xs)} {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)] {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V} {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV)) (hl : CornerLink (towerR (realization U) (envDetector U S) Xs gens) o hp) (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι) {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA) {P : Word.Mat U.F₁.dim S S} (hcn : CutNatural Xs gens P) (hc : CentralUnit (tcDagger Xs gens) o)
    [Subsingleton (towerSum Xs gens o L).ι] (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _)
    (hA : word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (hLp : ∀ W : Word (Bool ⊕ κ), (towerR (realization U) (envDetector U S) Xs gens).map
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.X) hp hV)
    (hLq : ∀ W : Word (Bool ⊕ κ),
      cornerProjT (real (fun _ : Bool ⊕ κ => L) W) = (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    (hLπ : (towerR (realization U) (envDetector U S) Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR (realization U) (envDetector U S) Xs gens).obj (cornerUnder L).obj.X) hp hV))
    {c : SheetCode} {Lv : List ℝ} (T : OrdLitTable c Lv)
    (e1 : Word.Index U.F₁.dim (word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOf c))
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hrow : ∀ ρ ∈ oRows c T.nl, ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
        (canonL (List.replicate (rowLen T.len ρ) ())), f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate (rowLen T.len ρ) ())) ⬝ (P ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate (T.len (T.leaf ρ)) ())) ⬝
          (P ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
            (canonL (List.replicate (T.len (T.leaf ρ)) ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (T.len (T.leaf ρ)) ()))) f = T.coef ρ)
    (hcup : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (P ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 0 ())) ⬝
          (P ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 0 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 0 ()))) f = palVal c Lv 12)
    (hpj : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (P ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝
          (P ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ()))) f =
          fmul (qOf c * qOf c) (qOf c) (qOf c * qOf c) T.J (fadj (qOf c * qOf c) (qOf c) T.J)) :
    ∃ (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y))
      (RT : OrdRealTable (cornerFunctor Fo hl).ranges Rm D hz T Gs),
      RT.codeA = lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1 ∧
      RT.jA = towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL D w
        (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz ∧
      RT.dec = towerWordDec (β := fun X : FrameCat U => Word.Index U.F₁.dim (word X)) (realization U) Fo hl L idxL
        D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 (fun X => frameEncoder X) hz
        ((refFrobenius U).τ (Supported.pA hp)) ∧
      Gs.length = (oRows c T.nl).length + 2 ∧
      ∀ g ∈ Gs, ∃ n m : ℕ, g.1 = lwA (.inr iA) n ∧ g.2.1 = lwA (.inr iA) m ∧
        (n + m ≤ 4 ∨ ∃ ρ ∈ oRows c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ) :=
  exists_ordRealTableAt codePeriod (U := U) (S := S) (Ξ := Ξ) (Xs := Xs) (gens := gens) (o := o) (r := r) (V := V) (hV := hV) (hp := hp) (Fo := Fo) (hl := hl) (L := L) (idxL := idxL) (κ := κ) (Rm := Rm) (D := D) (iA := iA) (w := w) (P := P) (hcn := hcn) (hc := hc) (hLB := hLB) (hA := hA) (hLp := hLp) (hLq := hLq) (hw := hw) (hLπ := hLπ) (hLR := hLR) (c := c) (Lv := Lv) (T := T) (e1 := e1) (z := z) (hz := hz) (hrow := hrow) (hcup := hcup) (hpj := hpj)

end Table

section Replica

open SymPlGH.Evaluation.Ordinary SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType SymPlGH.Assembly
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
  (Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀) (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ)

/-- The detector of the frame ambient of the replica. -/
local notation "Zr" => zXs (replicaProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
  (replicaProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The generators of `Tc` at the frame ambient of the replica: the strand. -/
local notation "Sr" => replicaGens Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The frame input of the replica. -/
local notation "Ur" => replicaFrameInput Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The strand of the frame ambient of the replica as an object of `Tc`. -/
local notation "Yr" => frameStrandTc _ _ _ Sr (replica_strand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The range of the envelope under the compressed strand has the identity projection. -/
theorem replica_strand_under_p (o : 𝟙_ (NaturalComponent Zr Sr) ⟶ 𝟙_ (NaturalComponent Zr Sr))
    [Fact (UnitProj (tcDagger Zr Sr) o)] :
    (tcUnder (cornerUnder (incl (Corner.dagger (d := tcDagger Zr Sr) (o := o))
      (Pair.cmp o (incl (tcDagger Zr Sr) Yr))))).obj.p = 𝟙 _ := rfl

/-- The compressed strand lies over a single summand. -/
theorem replica_strand_single (o : 𝟙_ (NaturalComponent Zr Sr) ⟶ 𝟙_ (NaturalComponent Zr Sr))
    [Fact (UnitProj (tcDagger Zr Sr) o)] :
    Subsingleton (towerSum Zr Sr o (incl (Corner.dagger (d := tcDagger Zr Sr) (o := o))
      (Pair.cmp o (incl (tcDagger Zr Sr) Yr)))).ι :=
  show Subsingleton PUnit from inferInstance

/-- The summand under one copy of the compressed strand is the strand word. -/
theorem replica_strand_word (o : 𝟙_ (NaturalComponent Zr Sr) ⟶ 𝟙_ (NaturalComponent Zr Sr))
    [Fact (UnitProj (tcDagger Zr Sr) o)] (idxL : (towerSum Zr Sr o (incl (Corner.dagger (d := tcDagger Zr Sr) (o := o))
      (Pair.cmp o (incl (tcDagger Zr Sr) Yr)))).ι) {κ : Type} (iA : κ) :
    word (towerWordSum Zr Sr o (incl (Corner.dagger (d := tcDagger Zr Sr) (o := o))
      (Pair.cmp o (incl (tcDagger Zr Sr) Yr))) idxL (.inr iA) 1) = .letter () := rfl

/-- **A generated matrix natural for the aggregate detector of the replica lift is a generated matrix passing the
crossing of the pair cut by the aggregate probe** (`replica_cut_of_natural`), with the same flat matrix. -/
theorem replica_cutMat_of_natural {X Y : Word Unit} {r c : ℕ} (eY : Word.Index (Ur).F₁.dim Y ≃ Fin r)
    (eX : Word.Index (Ur).F₁.dim X ≃ Fin c) {Mt : FM}
    (h : ∃ M : Word.Mat (scalarAlphabet (Lf.replicaMat R).order).dim X Y,
      (liftAggDetector (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale)
        (R.frt frt)).Natural (ofSflat (X := ⟨X⟩) (Y := ⟨Y⟩) M) ∧
      M ∈ (Ur).alph.homSpan X Y ∧ matE eY eX M = Mt) :
    ∃ f : Word.Mat (Ur).F₁.dim X Y, f ∈ (Ur).alph.homSpan _ _ ∧
      (Ur).Φ.passage.c pair Y ⬝ (replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat (Ur).F₁.dim pair pair)) ⬝ (Ur).Φ.passage.c pair X ⬝
          (replicaProbe Lf hdiag scale frt R Dr hlin r₀ c₀ ⊗ₖ (1 : Word.Mat (Ur).F₁.dim X X)) ∧
      matE eY eX f = Mt :=
  h.elim fun M hM => ⟨M, hM.2.1, (sflat_ofSflat (X := ⟨X⟩) (Y := ⟨Y⟩) M) ▸
    replica_cut_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ hM.1, hM.2.2⟩

set_option hygiene false in
/-- The compressed strand of the replica as a range of the corner of `o`. -/
local notation "Lr" => incl (Corner.dagger (d := tcDagger Zr Sr) (o := o)) (Pair.cmp o (incl (tcDagger Zr Sr) Yr))

set_option hygiene false in
/-- The numbering of the coordinates of the letter `A` by `e1` through the strand word. -/
local notation "Er" =>
  ((eqIdx (Ur).F₁.dim (replica_strand_word Lf hdiag scale frt R Dr hlin r₀ c₀ o idxL iA)).symm.trans e1)

/-- **The realized layer of an ordinary literal table at the compressed strand of the replica**
(Section 43): at a central
unit component `o` of `Tc` at the frame ambient of the replica with a link to the reference,
a unitary inclusion `w` of the compressed strand in a remainder, and generated matrices natural for the aggregate
detector of the replica lift between right-nested powers of the letter whose flat matrices, in the row-major numbers
of the letter numbered by `e1`, are the coefficients of the rows, the cup of `A` and `J J^†`, the generators of these
matrices on the words in the compressed strand form the realized layer of the table, with the code of the strand,
the encoding `towerWordJ` and the decoding `towerWordDec`. -/
theorem replica_ordRealTableAt (o : 𝟙_ (NaturalComponent Zr Sr) ⟶ 𝟙_ (NaturalComponent Zr Sr))
    [Fact (UnitProj (tcDagger Zr Sr) o)] (hc : CentralUnit (tcDagger Zr Sr) o) {r : ℕ}
    {V : Matrix (Fin (Ur).N) (Fin r) ℂ} (hV : CornerData (cornerAlg ((Ur).B.frame_corner (Ur).D (Ur).m)) V)
    {hp : V * Vᴴ ∈ cornerAlg ((Ur).B.frame_corner (Ur).D (Ur).m)}
    (hl : CornerLink (towerR (realization Ur) (envDetector Ur pair) Zr Sr) o hp)
    (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Zr Sr) (o := o))) {κ : Type} [Fintype κ]
    {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Zr Sr) (o := o))} {iA : κ} (w : Lr ⟶ Rm iA)
    (hw : IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Zr Sr) (o := o))) w)
    (idxL : (towerSum Zr Sr o Lr).ι) {c : SheetCode} {Lv : List ℝ} (T : OrdLitTableAt pf c Lv)
    (e1 : Word.Index (Ur).F₁.dim (word (towerWordSum Zr Sr o Lr idxL (.inr iA) 1)) ≃ Fin (qOfAt pf c))
    {z : TargetRanges (Corner.dagger (d := tcDagger Zr Sr) (o := o))} (hz : 𝟙 z = 0)
    (hrow : ∀ ρ ∈ oRowsAt pf c T.nl, ∃ M : Word.Mat (scalarAlphabet (Lf.replicaMat R).order).dim
        (canonL (List.replicate (T.len (T.leaf ρ)) ())) (canonL (List.replicate (rowLen T.len ρ) ())),
      (liftAggDetector (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale)
        (R.frt frt)).Natural (ofSflat (X := ⟨_⟩) (Y := ⟨_⟩) M) ∧ M ∈ (Ur).alph.homSpan _ _ ∧
      matE (treeNum Er (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum Er (canonL (List.replicate (T.len (T.leaf ρ)) ()))) M = T.coef ρ)
    (hcup : ∃ M : Word.Mat (scalarAlphabet (Lf.replicaMat R).order).dim (canonL (List.replicate 0 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale)
        (R.frt frt)).Natural (ofSflat (X := ⟨_⟩) (Y := ⟨_⟩) M) ∧ M ∈ (Ur).alph.homSpan _ _ ∧
      matE (treeNum Er (canonL (List.replicate 2 ()))) (treeNum Er (canonL (List.replicate 0 ()))) M =
        palValAt pf c Lv 12)
    (hpj : ∃ M : Word.Mat (scalarAlphabet (Lf.replicaMat R).order).dim (canonL (List.replicate 2 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale)
        (R.frt frt)).Natural (ofSflat (X := ⟨_⟩) (Y := ⟨_⟩) M) ∧ M ∈ (Ur).alph.homSpan _ _ ∧
      matE (treeNum Er (canonL (List.replicate 2 ()))) (treeNum Er (canonL (List.replicate 2 ()))) M =
        fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J)) :
    ∃ (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y))
      (RT : OrdRealTableAt pf (cornerFunctor (cornerRefFrobenius hV) hl).ranges Rm D hz T Gs),
      RT.codeA = lcode (bimE (cornerFunctor (cornerRefFrobenius hV) hl).ranges Rm D z) (.inr iA) + 1 ∧
      RT.jA = towerWordJ (β := fun X : FrameCat Ur => Word.Index (Ur).F₁.dim (word X)) (realization Ur)
        (cornerRefFrobenius hV) hl Lr idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1
        (fun X => frameEncoder X) hz ∧
      RT.dec = towerWordDec (β := fun X : FrameCat Ur => Word.Index (Ur).F₁.dim (word X)) (realization Ur)
        (cornerRefFrobenius hV) hl Lr idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1
        (fun X => frameEncoder X) hz ((refFrobenius Ur).τ (Supported.pA hp)) ∧
      Gs.length = (oRowsAt pf c T.nl).length + 2 ∧
      ∀ g ∈ Gs, ∃ n m : ℕ, g.1 = lwA (.inr iA) n ∧ g.2.1 = lwA (.inr iA) m ∧
        (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ) :=
  have := replica_strand_single Lf hdiag scale frt R Dr hlin r₀ c₀ o
  exists_ordRealTableAt pf (cornerRefFrobenius hV) hl Lr idxL D w
    (cutNatural_zXs (replicaProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (replicaProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (replicaProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)
      (replicaProbe_code Lf hdiag scale frt R Dr hlin r₀ c₀) Sr) hc
    (replica_strand_under_p Lf hdiag scale frt R Dr hlin r₀ c₀ o)
    (replica_strand_word Lf hdiag scale frt R Dr hlin r₀ c₀ o idxL iA)
    (cmp_towerR_map_real hl Lr hc.central Yr rfl) (cmp_real_p Lr Yr rfl) hw.1
    (map_cornerUnder_cmp (realization Ur) hl hc.central Yr)
    (congrArg mat (leftP_eq_rightP_tc (realization Ur) hl hc.central Yr)) T e1 hz
    (fun ρ hρ => replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ (hrow ρ hρ))
    (replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ hcup)
    (replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ hpj)

end Replica

end SymPlGH.Decision.Compile.Bal.OrdPal
