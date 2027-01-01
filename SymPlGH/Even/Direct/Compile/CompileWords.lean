module

public import SymPlGH.Even.Direct.Compile.CompileWordCaps

/-!
# Compressed expressions between words of letters

See Section 14.
`WDenotes c U V G`: the compressed expression `c` denotes the function `G` of index lists from the
word `U` of letters to the word `V` (the datum words are the images of `U`, `V` under the letter map
of the expansion). On words whose datum letters have the dimensions of the table (`Fits`), the rules
are those of `Expr.eval`: a composition sums over the assignments of the middle word (`sumOver`), a
tensor product splits the index lists, an identity compares them, and the genuine cup and cap of a
word pair the two halves (`cupRep`, `capRep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
  (X : CompressedExpansion S) (ws : WordProgram)

/-- **A compressed expression denotes a function from the word `U` to the word `V`.** -/
def WDenotes (c : CExpr S) (U V : Word) (G : List ℕ → List ℕ → K) : Prop :=
  Denotes dim mat X ws c (U.map X.letterOf) (V.map X.letterOf) G

/-- The genuine cups and caps of the expansion on fitting words are the identity pairings. -/
structure GenuineTurns (D : ℕ → ℕ) : Prop where
  cup : ∀ W : Word, Fits dim X.letterOf D W → ∃ e, X.cup W = some e ∧ MapRep dim mat e (cupRep W.length)
  cap : ∀ W : Word, Fits dim X.letterOf D W → ∃ e, X.cap W = some e ∧ MapRep dim mat e (capRep W.length)

variable {dim mat X ws}

/-- A denotation can be transported along equal words. -/
theorem Denotes.cast {c : CExpr S} {u v u' v' : List (Fin n)} {G : List ℕ → List ℕ → K}
    (h : Denotes dim mat X ws c u v G) (hu : u = u') (hv : v = v') : Denotes dim mat X ws c u' v' G := by
  subst hu hv
  exact h

variable (D : ℕ → ℕ)

/-- Summing over the indices of a fitting word is summing over its assignments. -/
theorem lsum_fits {W : Word} (fit : Fits dim X.letterOf D W) (H : List ℕ → K) :
    lsum dim (W.map X.letterOf) H = sumOver D W H :=
  sum_idxList W fit H

variable {D}

/-- Two functions agreeing on assignments of the two words give the same denotation. -/
theorem WDenotes.congr_valid {c : CExpr S} {U V : Word} {G G' : List ℕ → List ℕ → K}
    (h : WDenotes dim mat X ws c U V G) (fU : Fits dim X.letterOf D U) (fV : Fits dim X.letterOf D V)
    (same : ∀ o i, Valid D V o → Valid D U i → G o i = G' o i) : WDenotes dim mat X ws c U V G' :=
  Denotes.congr h fun y x => same _ _ (valid_idxList V fV y) (valid_idxList U fU x)

/-- The word denotation of a composite is the summed product of the denotations of its factors. -/
theorem wdenotes_comp {c c' : CExpr S} {U V W : Word} {Gf Gg : List ℕ → List ℕ → K}
    (hf : WDenotes dim mat X ws c U V Gf) (hg : WDenotes dim mat X ws c' V W Gg) (fV : Fits dim X.letterOf D V) :
    WDenotes dim mat X ws (.comp c c') U W fun o i => sumOver D V fun m => Gg o m * Gf m i :=
  (denotes_comp hf hg).congr fun _ _ => lsum_fits D fV _

/-- The word denotation of a tensor is the product of the denotations of its factors. -/
theorem wdenotes_tensor {c c' : CExpr S} {U V U' V' : Word} {Gf Gg : List ℕ → List ℕ → K}
    (hf : WDenotes dim mat X ws c U V Gf) (hg : WDenotes dim mat X ws c' U' V' Gg) :
    WDenotes dim mat X ws (.tensor c c') (U ++ U') (V ++ V') fun o i =>
      Gf (o.take V.length) (i.take U.length) * Gg (o.drop V.length) (i.drop U.length) := by
  have h := denotes_tensor hf hg
  simp only [List.length_map] at h
  exact h.cast (List.map_append ..).symm (List.map_append ..).symm

/-- An identity denotes the Kronecker delta on its port word. -/
theorem wdenotes_identity (w : ℕ × Bool) :
    WDenotes dim mat X ws (.identity w) (portWordAt ws w) (portWordAt ws w) fun o i => if o = i then 1 else 0 :=
  denotes_identity w

/-- A cup denotes the cup representation on its port word. -/
theorem wdenotes_cup (turns : GenuineTurns dim mat X D) (w : ℕ × Bool) (fit : Fits dim X.letterOf D (portWordAt ws w)) :
    WDenotes dim mat X ws (.cup w) [] (portWordAt ws w ++ WordNode.dualWord (portWordAt ws w))
      (cupRep (portWordAt ws w).length) := by
  obtain ⟨e,he,rep⟩ := turns.cup _ fit
  exact denotes_cup w he rep

/-- A cap denotes the cap representation on its port word. -/
theorem wdenotes_cap (turns : GenuineTurns dim mat X D) (w : ℕ × Bool) (fit : Fits dim X.letterOf D (portWordAt ws w)) :
    WDenotes dim mat X ws (.cap w) (WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w) []
      (capRep (portWordAt ws w).length) := by
  obtain ⟨e,he,rep⟩ := turns.cap _ fit
  exact denotes_cap w he rep

/-- A word denotation can be transported along equal words. -/
theorem WDenotes.cast {c : CExpr S} {U V U' V' : Word} {G : List ℕ → List ℕ → K}
    (h : WDenotes dim mat X ws c U V G) (hU : U = U') (hV : V = V') : WDenotes dim mat X ws c U' V' G := by
  subst hU hV
  exact h

/-- A closed compressed expression denoting `G` expands to a closed plane expression of value `G [] []`. -/
theorem WDenotes.closed {c : CExpr S} {G : List ℕ → List ℕ → K} (h : WDenotes dim mat X ws c [] [] G) :
    ∃ (e : OExpr S [] []) (ps : List ℕ), CExpr.expandVars X ws c = some (⟨[],[],e⟩,ps) ∧
      SymPlGH.Evaluation.Odd.Record.Expr.value dim mat e () () = G [] [] :=
  Denotes.closed h

end SymPlGH.Record.Direct
