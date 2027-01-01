module

public import SymPlGH.Paper.Section14WrapReadsMove
public import SymPlGH.Paper.Section14WrapCrossBare

/-!
# The dual colour passing a letter from its left (Lemma 14.51, the crossing wraps of `D⁺`)

The dual colour passing a one-letter port from its left is `crossDualX cA L kA`: the read cup `cA` of the colour, the
colour passing the letter from its right `L`, and the read cap `kA` of the colour. Its value is the bent crossing
`bentCrossMat` of the values of the three pieces (`unitOf_crossDualX`). The readers of the read cup and the read cap
lie on one strand of the colour: moved off the crossing (the genuine cup and cap being killed by their readers at two
different slots), they read the outer ends of the strand, at the output and at the input of the bent crossing
(`bentCrossMat_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section CrossDual

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The bent crossing of the dual colour**: the cap of the colour beside the identities, the colour passing the
letter from its right between the identities of the dual colour, and the cup of the colour beside the identities, for
the values `Ucup`, `UL`, `Ucap` of the three pieces. -/
def bentCrossMat {a c c₁ c' : Fin R.letters}
    (Ucup : Matrix (R.Reg × WordIdx R.letterDim [c₁, c']) (R.Reg × WordIdx R.letterDim []) L.K)
    (UL : Matrix (R.Reg × WordIdx R.letterDim ([c] ++ [a])) (R.Reg × WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (Ucap : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [c', c]) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim ([] ++ ([a] ++ [c']))) (R.Reg × WordIdx R.letterDim ([c'] ++ ([a] ++ [])))
      L.K :=
  (firstOnR Ucap (WordIdx R.letterDim ([a] ++ [c']))).submatrix (catEquiv [] ([a] ++ [c'])) (catEquiv [c', c] ([a] ++ [c']))
  * (@id (Matrix (R.Reg × WordIdx R.letterDim ([c', c] ++ ([a] ++ [c'])))
      (R.Reg × WordIdx R.letterDim ([c'] ++ ([a] ++ [c₁, c']))) L.K) (R.extLR laws [c'] [c'] UL))
  * (passOnR (wordPassage (R.refPassage laws) [c']) ((passOnR (wordPassage (R.refPassage laws) [a]) Ucup).submatrix
      (catEquiv [a] [c₁, c']) (catEquiv [a] []))).submatrix (catEquiv [c'] ([a] ++ [c₁, c'])) (catEquiv [c'] ([a] ++ []))

/-- **The value of the dual colour passing a letter** is the bent crossing of the values of its pieces. -/
theorem unitOf_crossDualX {a c c₁ c' : Fin R.letters} (cA : OExpr R.signature [] [c₁, c'])
    (Lx : OExpr R.signature ([] ++ [a, c₁]) ([c] ++ [a])) (kA : OExpr R.signature [c', c] [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.crossDualX cA Lx kA))
    (hc : R.ConsistentNode laws (Section14Record.crossDualX cA Lx kA) ℓ) :
    R.unitOf laws (Section14Record.crossDualX cA Lx kA) ℓ =
      bentCrossMat laws (R.unitOf laws cA ℓ.2.1.2.2.2.2) (R.unitOf laws Lx ℓ.2.2.2.1.2.2.2.1)
        (R.unitOf laws kA ℓ.2.2.2.2.2.1) := by
  have hcA := hc.1
  have hcB := hc.2.1.1
  have hcC := hc.2.1.2.1
  have hg1 : R.unitOf laws (Expr.tensor (Expr.id [a]) (Expr.id [c'])) ℓ.2.2.2.2.2.2 = 1 := by
    rw [R.unitOf_tensor_id_left laws [a] (Expr.id [c']) _ hcC.2.1, R.unitOf_id laws [c'] _ hcC.2.1.2.1, passOnR_one,
      Matrix.submatrix_one_equiv]
  unfold Section14Record.crossDualX
  rw [R.unitOf_comp laws _ _ ℓ hc]
  erw [R.unitOf_comp laws _ _ ℓ.2.2 hc.2.1]
  erw [R.unitOf_tensor_id_left laws [c'] _ ℓ.2.1 hcA, R.unitOf_tensor_id_left laws [a] cA ℓ.2.1.2.2 hcA.2.1,
    R.unitOf_tensor_id_id laws [c'] [c'] Lx ℓ.2.2.2.1 hcB,
    R.unitOf_tensor_one_right laws kA _ ℓ.2.2.2.2 hcC hg1]
  rfl

/-- **The readers of the read cup and the read cap of the colour, moved to the outer ends of the strand**: the reader
of the right leg of the cup at `p₀` and that of the left leg of the cap at `p₁` are the reader of the output dual
colour at `p₀` and that of the input dual colour at `p₁` of the bent crossing. -/
theorem bentCrossMat_reads {a c c₁ c' : Fin R.letters}
    (Ucup : Matrix (R.Reg × WordIdx R.letterDim [c₁, c']) (R.Reg × WordIdx R.letterDim []) L.K)
    (UL : Matrix (R.Reg × WordIdx R.letterDim ([c] ++ [a])) (R.Reg × WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (Ucap : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [c', c]) L.K)
    (hcup : R.LeftLinR laws Ucup) (hLl : R.LeftLinR laws UL)
    (hLr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) ([] ++ [a, c₁]))
      (wordPassage (R.refPassage laws) ([c] ++ [a])) UL)
    (hcap : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [c', c])
      (wordPassage (R.refPassage laws) []) Ucap) (p₀ p₁ : ℕ) :
    bentCrossMat laws (R.selAtO laws [c₁, c'] (optPos [none, some p₀]) * Ucup) UL
        (Ucap * R.selAtO laws [c', c] (optPos [some p₁, none])) =
      R.selAtO laws ([] ++ ([a] ++ [c'])) (R.appendPosO [] (fun _ => none)
          (R.appendPosO [a] (fun _ => none) (optPos [some p₀]))) *
        bentCrossMat laws Ucup UL Ucap *
        R.selAtO laws ([c'] ++ ([a] ++ [])) (R.appendPosO [c'] (optPos [some p₁]) (fun _ => none)) := by
  classical
  set Cg := (firstOnR Ucap (WordIdx R.letterDim ([a] ++ [c']))).submatrix (catEquiv [] ([a] ++ [c']))
    (catEquiv [c', c] ([a] ++ [c'])) with hCg
  set Bm := (@id (Matrix (R.Reg × WordIdx R.letterDim ([c', c] ++ ([a] ++ [c'])))
      (R.Reg × WordIdx R.letterDim ([c'] ++ ([a] ++ [c₁, c']))) L.K) (R.extLR laws [c'] [c'] UL)) with hBm
  set inner := (passOnR (wordPassage (R.refPassage laws) [a]) Ucup).submatrix
    (catEquiv [a] [c₁, c']) (catEquiv [a] []) with hinner
  set Ag := (passOnR (wordPassage (R.refPassage laws) [c']) inner).submatrix (catEquiv [c'] ([a] ++ [c₁, c']))
    (catEquiv [c'] ([a] ++ [])) with hAg
  -- the readers multiplying the pieces
  have hA : (passOnR (wordPassage (R.refPassage laws) [c']) ((passOnR (wordPassage (R.refPassage laws) [a])
      (R.selAtO laws [c₁, c'] (optPos [none, some p₀]) * Ucup)).submatrix (catEquiv [a] [c₁, c'])
        (catEquiv [a] []))).submatrix (catEquiv [c'] ([a] ++ [c₁, c'])) (catEquiv [c'] ([a] ++ [])) =
      R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
        (R.appendPosO [a] (fun _ => none) (optPos [none, some p₀]))) * Ag := by
    rw [R.passOnR_sel_mul laws [a], R.passOnR_sel_mul laws [c']]
  have hC : (firstOnR (Ucap * R.selAtO laws [c', c] (optPos [some p₁, none])) (WordIdx R.letterDim ([a] ++ [c']))).submatrix
      (catEquiv [] ([a] ++ [c'])) (catEquiv [c', c] ([a] ++ [c'])) =
      Cg * R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (optPos [some p₁, none]) (fun _ => none)) :=
    R.firstOnR_mul_sel laws ([a] ++ [c']) _ Ucap
  -- the reader of the cap moves to the input of the crossing layer
  have s1 : R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (optPos [some p₁, none]) (fun _ => none)) *
      Bm = Bm * R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (optPos [some p₁]) (fun _ => none)) := by
    have h := R.extLR_reads_left laws [c'] [c'] UL hLl (optPos [some p₁])
    have e : R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (optPos [some p₁, none]) (fun _ => none)) =
        R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c'] (optPos [some p₁]) (fun _ => none)) :=
      R.selAtO_congr laws _ _ _ fun k hk => by
        rcases k with _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
    rw [e]
    exact h
  -- the reader of the cup moves to the output of the crossing layer
  have s2 : Bm * R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
        (R.appendPosO [a] (fun _ => none) (optPos [none, some p₀]))) =
      R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (fun _ => none)
        (R.appendPosO [a] (fun _ => none) (optPos [some p₀]))) * Bm := by
    have h := R.extLR_reads_right laws [c'] [c'] UL hLr (optPos [some p₀])
    have e : R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
        (R.appendPosO [a] (fun _ => none) (optPos [none, some p₀]))) =
        R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
          (R.appendPosO ([] ++ [a, c₁]) (fun _ => none) (optPos [some p₀]))) :=
      R.selAtO_congr laws _ _ _ fun k hk => by
        rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
    have e' : R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (fun _ => none)
        (R.appendPosO [a] (fun _ => none) (optPos [some p₀]))) =
        R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c'] (fun _ => none)
          (R.appendPosO ([c] ++ [a]) (fun _ => none) (optPos [some p₀]))) :=
      R.selAtO_congr laws _ _ _ fun k hk => by
        rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
    rw [e, e']
    exact h.symm
  -- the reader of the cup moves through the cap layer
  have s3 : Cg * R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (fun _ => none)
        (R.appendPosO [a] (fun _ => none) (optPos [some p₀]))) =
      R.selAtO laws ([] ++ ([a] ++ [c'])) (R.appendPosO [] (fun _ => none)
        (R.appendPosO [a] (fun _ => none) (optPos [some p₀]))) * Cg :=
    (R.firstOnR_reads_right laws ([a] ++ [c']) Ucap hcap (R.appendPosO [a] (fun _ => none) (optPos [some p₀]))).symm
  -- the reader of the cap moves through the cup layer
  have s4 : R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (optPos [some p₁]) (fun _ => none)) * Ag =
      Ag * R.selAtO laws ([c'] ++ ([a] ++ [])) (R.appendPosO [c'] (optPos [some p₁]) (fun _ => none)) :=
    R.passOnR_reads_left laws [c'] inner
      (R.leftLinR_submatrix_cat laws [a] [] [a] [c₁, c'] _ (R.leftLinR_passOnR laws [a] Ucup hcup)) (optPos [some p₁])
  -- the two readers at the input of the crossing layer commute
  have s5 : R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (optPos [some p₁]) (fun _ => none)) *
      R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
        (R.appendPosO [a] (fun _ => none) (optPos [none, some p₀]))) =
      R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
        (R.appendPosO [a] (fun _ => none) (optPos [none, some p₀]))) *
      R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (optPos [some p₁]) (fun _ => none)) :=
    R.selAtO_comm laws _ _ _
  unfold bentCrossMat
  rw [hA, hC]
  calc Cg * R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (optPos [some p₁, none]) (fun _ => none)) *
        Bm * (R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
          (R.appendPosO [a] (fun _ => none) (optPos [none, some p₀]))) * Ag)
      = Cg * (R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (optPos [some p₁, none])
          (fun _ => none)) * Bm) * (R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
          (R.appendPosO [a] (fun _ => none) (optPos [none, some p₀]))) * Ag) := by
        simp only [Matrix.mul_assoc]
    _ = Cg * Bm * (R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (optPos [some p₁])
          (fun _ => none)) * R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
          (R.appendPosO [a] (fun _ => none) (optPos [none, some p₀])))) * Ag := by
        rw [s1]; simp only [Matrix.mul_assoc]
    _ = Cg * (Bm * R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (fun _ => none)
          (R.appendPosO [a] (fun _ => none) (optPos [none, some p₀])))) *
          (R.selAtO laws ([c'] ++ ([a] ++ [c₁, c'])) (R.appendPosO [c'] (optPos [some p₁]) (fun _ => none)) * Ag) := by
        rw [s5]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [s2, s4, ← Matrix.mul_assoc Cg, s3]; simp only [Matrix.mul_assoc]; rfl


/-- The product of the reader of the first letter and that of the second letter of a word of two letters. -/
theorem selAtO_pair_mul (x y : Fin R.letters) (s t : Option ℕ) :
    R.selAtO laws [x, y] (optPos [s, none]) * R.selAtO laws [x, y] (optPos [none, t]) =
      R.selAtO laws [x, y] (optPos [s, t]) := by
  rw [selAtO_mul_selAtO_split laws x [y]]
  have h1 : R.readerAtO x (optPos [s, none] 0) * R.readerAtO x (optPos [none, t] 0) = R.readerAtO x s := by
    simp [optPos, RecordDatum.readerAtO]
  have h2 : R.selAtO laws [y] (fun k => optPos [s, none] (k + 1)) = 1 := by
    rw [← R.selAtO_none laws [y]]
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rcases k with _ | k
    · simp [optPos]
    · simp at hk
  have h3 : R.selAtO laws [y] (fun k => optPos [none, t] (k + 1)) = R.selAtO laws [y] (fun k => optPos [s, t] (k + 1)) :=
    R.selAtO_congr laws _ _ _ fun k hk => by
      rcases k with _ | k
      · simp [optPos]
      · simp at hk
  rw [h1, h2, Matrix.one_mul, h3]
  simp only [RecordDatum.selAtO]
  rfl

/-- **A reader at both legs of a genuine cup is the reader of its right leg** (the cup being killed by its readers at
two different slots). -/
theorem cup_reads_right {c₁ c' : Fin R.letters}
    (Ucup : Matrix (R.Reg × WordIdx R.letterDim [c₁, c']) (R.Reg × WordIdx R.letterDim []) L.K)
    (hK : ∀ i j : ℕ, i ≠ j → R.selAt laws [c₁, c'] (fun k => if k = 0 then i else j) * Ucup = 0) (p : ℕ) :
    R.selAtO laws [c₁, c'] (optPos [some p, some p]) * Ucup = R.selAtO laws [c₁, c'] (optPos [none, some p]) * Ucup := by
  have hO := selAtO_outEq_of_kill Ucup hK p
  rw [← selAtO_pair_mul laws c₁ c' (some p) (some p), Matrix.mul_assoc, ← hO, ← Matrix.mul_assoc,
    R.selAtO_absorb laws _ _ _ (fun k _ => Or.inr rfl), hO]

/-- **A reader at both legs of a genuine cap is the reader of its left leg** (the cap being killed by its readers at
two different slots). -/
theorem cap_reads_left {c' c : Fin R.letters}
    (Ucap : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [c', c]) L.K)
    (hK : ∀ i j : ℕ, i ≠ j → Ucap * R.selAt laws [c', c] (fun k => if k = 0 then i else j) = 0) (p : ℕ) :
    Ucap * R.selAtO laws [c', c] (optPos [some p, some p]) = Ucap * R.selAtO laws [c', c] (optPos [some p, none]) := by
  have hI := selAtO_inEq_of_kill Ucap hK p
  rw [← selAtO_pair_mul laws c' c (some p) (some p), ← Matrix.mul_assoc, hI, Matrix.mul_assoc,
    R.selAtO_absorb laws _ _ _ (fun k _ => Or.inr rfl), ← hI]

/-- The bent crossing with a zero cup is zero. -/
theorem bentCrossMat_zero_cup {a c c₁ c' : Fin R.letters}
    (UL : Matrix (R.Reg × WordIdx R.letterDim ([c] ++ [a])) (R.Reg × WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (Ucap : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [c', c]) L.K) :
    bentCrossMat laws (0 : Matrix (R.Reg × WordIdx R.letterDim [c₁, c']) (R.Reg × WordIdx R.letterDim []) L.K) UL Ucap
      = 0 := by
  unfold bentCrossMat
  rw [passOnR_zero]
  simp [passOnR_zero]

/-- The bent crossing with a zero cap is zero. -/
theorem bentCrossMat_zero_cap {a c c₁ c' : Fin R.letters}
    (Ucup : Matrix (R.Reg × WordIdx R.letterDim [c₁, c']) (R.Reg × WordIdx R.letterDim []) L.K)
    (UL : Matrix (R.Reg × WordIdx R.letterDim ([c] ++ [a])) (R.Reg × WordIdx R.letterDim ([] ++ [a, c₁])) L.K) :
    bentCrossMat laws Ucup UL (0 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [c', c]) L.K)
      = 0 := by
  unfold bentCrossMat
  rw [firstOnR_zero]
  simp

/-- **A reader of the colour at the output of the crossing is absorbed by the cap**: the bent crossing of a crossing
`Sₖ UX` reading its output colour at `k`, with the cap read at `p₁` on both legs, is the bent crossing of `UX` when
`k = p₁`, and zero otherwise. -/
theorem bentCrossMat_read_crossing {a c c₁ c' : Fin R.letters}
    (Ucup : Matrix (R.Reg × WordIdx R.letterDim [c₁, c']) (R.Reg × WordIdx R.letterDim []) L.K)
    (UX : Matrix (R.Reg × WordIdx R.letterDim ([c] ++ [a])) (R.Reg × WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (Ucap : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [c', c]) L.K) (k p₁ : ℕ) :
    bentCrossMat laws Ucup (R.selAtO laws ([c] ++ [a]) (optPos [some k, none]) * UX)
        (Ucap * R.selAtO laws [c', c] (optPos [some p₁, some p₁])) =
      if k = p₁ then bentCrossMat laws Ucup UX (Ucap * R.selAtO laws [c', c] (optPos [some p₁, some p₁])) else 0 := by
  classical
  have hsplit : (@id (Matrix (R.Reg × WordIdx R.letterDim ([c', c] ++ ([a] ++ [c'])))
      (R.Reg × WordIdx R.letterDim ([c'] ++ ([a] ++ [c₁, c']))) L.K)
      (R.extLR laws [c'] [c'] (R.selAtO laws ([c] ++ [a]) (optPos [some k, none]) * UX))) =
      R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (optPos [none, some k]) (fun _ => none)) *
      (@id (Matrix (R.Reg × WordIdx R.letterDim ([c', c] ++ ([a] ++ [c'])))
        (R.Reg × WordIdx R.letterDim ([c'] ++ ([a] ++ [c₁, c']))) L.K) (R.extLR laws [c'] [c'] UX)) := by
    have e : R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (optPos [none, some k]) (fun _ => none)) =
        R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c'] (fun _ => none)
          (R.appendPosO ([c] ++ [a]) (optPos [some k, none]) (fun _ => none))) :=
      R.selAtO_congr laws _ _ _ fun k hk => by
        rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
    rw [e]
    show R.extLR laws [c'] [c'] (R.selAtO laws ([c] ++ [a]) (optPos [some k, none]) * UX) =
      R.selAtO laws ([c'] ++ (([c] ++ [a]) ++ [c'])) (R.appendPosO [c'] (fun _ => none)
        (R.appendPosO ([c] ++ [a]) (optPos [some k, none]) (fun _ => none))) * R.extLR laws [c'] [c'] UX
    rw [← R.extLR_selAtO laws, R.extLR_mul laws]
  have hcap : (firstOnR (Ucap * R.selAtO laws [c', c] (optPos [some p₁, some p₁]))
      (WordIdx R.letterDim ([a] ++ [c']))).submatrix (catEquiv [] ([a] ++ [c'])) (catEquiv [c', c] ([a] ++ [c'])) *
      R.selAtO laws ([c', c] ++ ([a] ++ [c'])) (R.appendPosO [c', c] (optPos [none, some k]) (fun _ => none)) =
      (firstOnR (Ucap * (R.selAtO laws [c', c] (optPos [some p₁, some p₁]) *
        R.selAtO laws [c', c] (optPos [none, some k]))) (WordIdx R.letterDim ([a] ++ [c']))).submatrix
        (catEquiv [] ([a] ++ [c'])) (catEquiv [c', c] ([a] ++ [c'])) := by
    rw [← Matrix.mul_assoc]
    exact (R.firstOnR_mul_sel laws ([a] ++ [c']) (optPos [none, some k])
      (Ucap * R.selAtO laws [c', c] (optPos [some p₁, some p₁]))).symm
  unfold bentCrossMat
  rw [hsplit, ← Matrix.mul_assoc _ (R.selAtO laws _ _), hcap]
  by_cases hk : k = p₁
  · subst hk
    rw [R.selAtO_absorb laws _ _ _ (fun j _ => by
      rcases j with _ | _ | j <;> simp [optPos])]
    simp only [↓reduceIte]
  · rw [R.selAtO_mul_selAtO_eq_zero laws _ _ _ 1 (by simp) p₁ k (by simp [optPos]) (by simp [optPos]) (Ne.symm hk),
      Matrix.mul_zero, firstOnR_zero]
    simp [hk]

/-- **The laws of a bent crossing** (Lemma 14.42, the current of the dual colour passing a letter): it carries the
reader of the dual colour at every slot from its input to its output (the current square) and the reader of the
letter at every slot, and it has a right inverse. -/
def BentLaws {a c' : Fin R.letters}
    (B : Matrix (R.Reg × WordIdx R.letterDim ([] ++ ([a] ++ [c']))) (R.Reg × WordIdx R.letterDim ([c'] ++ ([a] ++ [])))
      L.K) : Prop :=
  (∀ p : ℕ, B * R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p, none]) =
      R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p]) * B) ∧
    (∀ n : ℕ, B * R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [none, some n]) =
      R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [some n, none]) * B) ∧
    ∃ W : Matrix (R.Reg × WordIdx R.letterDim ([c'] ++ ([a] ++ []))) (R.Reg × WordIdx R.letterDim ([] ++ ([a] ++ [c'])))
      L.K, B * W = 1

/-- **A bent crossing between the readers of the ends of the strand sees only the readers of its input and factors or
is killed**: for the readers of its output letter at `i` and of its output dual colour at `kc`, the input readers being
those of the dual colour at `p₁` and of the letter at `i`. -/
theorem layerOK_of_bent {a c' : Fin R.letters}
    (B : Matrix (R.Reg × WordIdx R.letterDim ([] ++ ([a] ++ [c']))) (R.Reg × WordIdx R.letterDim ([c'] ++ ([a] ++ [])))
      L.K) (hB : BentLaws laws B) (p₀ p₁ i kc : ℕ) :
    LayerOK (R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [some i, some kc]))
      (R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p₀]) * B *
        R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]))
      (R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, some i])) := by
  classical
  obtain ⟨hcur, hlet, W, hW⟩ := hB
  have hEm : R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, some i]) =
      R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) *
        R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [none, some i]) :=
    (selAtO_pair_mul laws c' a (some p₁) (some i)).symm
  have hSi : R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) *
      R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) =
      R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) := selAtO_idem laws _ _
  have hsq : R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p₀]) * B *
        R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) *
        R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, some i]) =
      R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [some i, none]) *
        (R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p₀]) * B *
          R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none])) := by
    rw [hEm]
    calc R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p₀]) * B *
          R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) *
          (R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) *
            R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [none, some i]))
        = R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p₀]) * B *
          (R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) *
            R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none])) *
            R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [none, some i]) := by simp only [Matrix.mul_assoc]
      _ = R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p₀]) * B *
          (R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) *
            R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [none, some i])) := by
          rw [hSi]; simp only [Matrix.mul_assoc]
      _ = R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p₀]) * (B *
            R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [none, some i])) *
          R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) := by
          rw [R.selAtO_comm laws _ (optPos [some p₁, none])]; simp only [Matrix.mul_assoc]
      _ = (R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p₀]) *
            R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [some i, none])) * B *
          R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none]) := by
          rw [hlet i]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [R.selAtO_comm laws _ (optPos [none, some p₀])]; simp only [Matrix.mul_assoc]
  refine layerOK_of_square_absorb hsq (R.selAtO_absorb laws _ _ _ fun k _ => ?_) ?_
  · rcases k with _ | _ | k <;> simp [optPos]
  by_cases h0 : kc = p₀
  · subst h0
    have hEo : R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [some i, some kc]) *
        R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some kc]) =
        R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [some i, some kc]) :=
      R.selAtO_absorb laws _ _ _ fun k _ => by rcases k with _ | _ | k <;> simp [optPos]
    have hEU : R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [some i, some kc]) *
        (R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some kc]) * B *
          R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some p₁, none])) =
        R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [some i, some kc]) *
          R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some p₁]) * B := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEo, Matrix.mul_assoc, hcur p₁, ← Matrix.mul_assoc]
    by_cases h1 : kc = p₁
    · subst h1
      refine Or.inl ⟨W, ?_⟩
      rw [← Matrix.mul_assoc, hEU, hEo, Matrix.mul_assoc, hW, Matrix.mul_one]
    · refine Or.inr ?_
      rw [hEU, R.selAtO_mul_selAtO_eq_zero laws _ _ _ 1 (by simp) kc p₁ (by simp [optPos]) (by simp [optPos]) h1,
        Matrix.zero_mul]
  · refine Or.inr ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      R.selAtO_mul_selAtO_eq_zero laws _ _ _ 1 (by simp) kc p₀ (by simp [optPos]) (by simp [optPos]) h0]
    simp

/-- **The dual colour passing a letter from its left sees only the readers of its input, and factors or is killed**
(Lemma 14.51, the crossing wraps of `D⁺`; Lemma 14.42, the current of the dual colour): `crossDualX` of the read cup
of the colour, the colour passing the letter from its right `Lx` (its value the reader of its output colour at a slot
`k` after a map `UX` whose bent crossing has the laws of the current, `BentLaws`), and the read cap of the colour, the
genuine cup and cap of the colour being killed by their readers at two different slots. For the readers of its output
letter at `i` and of its output dual colour at `kc`, the input readers are those of the dual colour at the slot of the
read cap and of the letter at `i`. -/
theorem crossDualX_layerOK {a c c₁ c' : Fin R.letters} (cupT : Expr R.signature [] [c₁, c'])
    (capT : Expr R.signature [c', c] []) (Lx : OExpr R.signature ([] ++ [a, c₁]) ([c] ++ [a]))
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [c', c] (fun k => if k = 0 then i else j) = 0)
    (htc : ∀ ℓ₁, R.ConsistentNode laws cupT ℓ₁ → R.topLabel cupT ℓ₁ = 1)
    (hL : ∀ ℓL, R.ConsistentNode laws Lx ℓL → ∃ (k : ℕ)
      (UX : Matrix (R.Reg × WordIdx R.letterDim ([c] ++ [a])) (R.Reg × WordIdx R.letterDim ([] ++ [a, c₁])) L.K),
      R.unitOf laws Lx ℓL = R.selAtO laws ([c] ++ [a]) (optPos [some k, none]) * UX ∧ R.LeftLinR laws UX ∧
      RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) ([] ++ [a, c₁]))
        (wordPassage (R.refPassage laws) ([c] ++ [a])) UX ∧
      ∀ ℓ₁ ℓ₃, R.ConsistentNode laws cupT ℓ₁ → R.ConsistentNode laws capT ℓ₃ →
        BentLaws laws (bentCrossMat laws (R.unitOf laws cupT ℓ₁) UX (R.unitOf laws capT ℓ₃)))
    (ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.crossDualX (Expr.comp cupT (readsOn (S := R.signature) [c₁, c']))
      Lx (Expr.comp (readsOn (S := R.signature) [c', c]) capT)))
    (hc : R.ConsistentNode laws (Section14Record.crossDualX (Expr.comp cupT (readsOn (S := R.signature) [c₁, c']))
      Lx (Expr.comp (readsOn (S := R.signature) [c', c]) capT)) ℓ) (i kc : ℕ) :
    LayerOK (R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [some i, some kc]))
      (R.unitOf laws (Section14Record.crossDualX (Expr.comp cupT (readsOn (S := R.signature) [c₁, c'])) Lx
        (Expr.comp (readsOn (S := R.signature) [c', c]) capT)) ℓ)
      (R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some (readsPos [c', c] ℓ.2.2.2.2.2.1.2.1 0), some i])) := by
  classical
  have hcA := hc.1.2.1.2.1
  have hcL := hc.2.1.1.2.1.1
  have hcK := hc.2.1.2.1.1
  rw [unitOf_crossDualX laws _ _ _ ℓ hc, unitOf_readCupT laws cupT _ hcA, unitOf_readCapT laws capT _ hcK]
  obtain ⟨k, UX, hUL, hXl, hXr, hB⟩ := hL _ hcL
  rw [hUL]
  set rp := readsPos [c₁, c'] ℓ.2.1.2.2.2.2.2.2 with hrp
  set rk := readsPos [c', c] ℓ.2.2.2.2.2.1.2.1 with hrk
  set Ucup := R.unitOf laws cupT ℓ.2.1.2.2.2.2.2.1 with hUcup
  set Ucap := R.unitOf laws capT ℓ.2.2.2.2.2.1.2.2 with hUcap
  have hkill0 : ∀ i j : ℕ, i ≠ j → R.selAt laws [c₁, c'] (fun k => if k = 0 then i else j) * Ucup = 0 := by
    intro i j hij
    have h := hKc i j hij _ hcA.1
    rw [selAtO_pair_some_some laws] at h
    exact h
  have hkill1 : ∀ i j : ℕ, i ≠ j → Ucap * R.selAt laws [c', c] (fun k => if k = 0 then i else j) = 0 :=
    fun i j hij => hK i j hij _ hcK.2.1
  have ecup : R.selAt laws [c₁, c'] rp = R.selAtO laws [c₁, c'] (optPos [some (rp 0), some (rp 1)]) := by
    rw [R.selAt_eq_selAtO laws]
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rcases k with _ | _ | k
    · simp [optPos]
    · simp [optPos]
    · simp at hk
  have ecap : R.selAt laws [c', c] rk = R.selAtO laws [c', c] (optPos [some (rk 0), some (rk 1)]) := by
    rw [R.selAt_eq_selAtO laws]
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rcases k with _ | _ | k
    · simp [optPos]
    · simp [optPos]
    · simp at hk
  rw [ecup, ecap]
  by_cases hp : rp 0 = rp 1
  · by_cases hq : rk 0 = rk 1
    · rw [← hp, ← hq, bentCrossMat_read_crossing laws]
      by_cases hk : k = rk 0
      · simp only [hk, ↓reduceIte]
        rw [cap_reads_left laws Ucap hkill1, cup_reads_right laws Ucup hkill0,
          bentCrossMat_reads laws Ucup UX Ucap (R.leftLinR_unitOf laws cupT _ (htc _ hcA.1)) hXl hXr
            (R.term_rightLin laws capT _) (rp 0) (rk 0)]
        have eo : R.selAtO laws ([] ++ ([a] ++ [c'])) (R.appendPosO [] (fun _ => none)
            (R.appendPosO [a] (fun _ => none) (optPos [some (rp 0)]))) =
            R.selAtO laws ([] ++ ([a] ++ [c'])) (optPos [none, some (rp 0)]) :=
          R.selAtO_congr laws _ _ _ fun k hk => by
            rcases k with _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
        have ei : R.selAtO laws ([c'] ++ ([a] ++ [])) (R.appendPosO [c'] (optPos [some (rk 0)]) (fun _ => none)) =
            R.selAtO laws ([c'] ++ ([a] ++ [])) (optPos [some (rk 0), none]) :=
          R.selAtO_congr laws _ _ _ fun k hk => by
            rcases k with _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
        rw [eo, ei]
        exact layerOK_of_bent laws _ (hB _ _ hcA.1 hcK.2.1) (rp 0) (rk 0) i kc
      · simp only [hk, ↓reduceIte]
        exact layerOK_of_kill _ (Matrix.mul_zero _)
    · have h0 : Ucap * R.selAtO laws [c', c] (optPos [some (rk 0), some (rk 1)]) = 0 := by
        rw [selAtO_pair_some_some laws]
        exact hkill1 _ _ hq
      rw [h0, bentCrossMat_zero_cap laws]
      exact layerOK_of_kill _ (Matrix.mul_zero _)
  · have h0 : R.selAtO laws [c₁, c'] (optPos [some (rp 0), some (rp 1)]) * Ucup = 0 := by
      rw [selAtO_pair_some_some laws]
      exact hkill0 _ _ hp
    rw [h0, bentCrossMat_zero_cup laws]
    exact layerOK_of_kill _ (Matrix.mul_zero _)

end CrossDual

end SymPlGH.Paper.StepsDiscs
