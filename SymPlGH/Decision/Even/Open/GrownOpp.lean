module

public import SymPlGH.Decision.Even.Open.Replay

/-!
# Opposite squares of grown decoders

Lemma 14.7: decoder equations are closed under COPY product; for the opposite equation the opposite physical
wire is passed across the two inputs in sequence and their outputs are multiplied, using the COPY square of
the crossing between the two physical wires, which the certificate checks. They are also closed under a stem
visit, which proves both equations for every grown fringe.

A tree of one strand without marks (`StrandTree`), built from COPY vertices, strips and decoders with the
opposite square, has the opposite square on its contour word, provided every strip word carries the source
cube `s_1 → s_1` (`StrandTree.StripsIn`):

* `StrandTree.oppSquareL`: trees of `A_L`, the opposite strand `A_R` (COPY: `oppSquareL_nil`,
  `oppSquareL_append`; strips: `oppSquareL_strip`);
* `StrandTree.oppSquareR`: trees of `A_R`, the opposite strand `A_L` (`oppSquareR_nil`, `oppSquareR_append`,
  `oppSquareR_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner MagicBlocks

mutual
/-- Every strip word of a tree satisfies `good`. -/
def StrandTree.StripsIn (good : Word → Prop) : StrandTree → Prop
  | .copy cs => cs.StripsIn good
  | .strip W c => good W ∧ c.StripsIn good
  | .decoder _ => True
  | .mark => True

/-- Every strip word of a forest satisfies `good`. -/
def StrandForest.StripsIn (good : Word → Prop) : StrandForest → Prop
  | .nil => True
  | .cons t rest => t.StripsIn good ∧ rest.StripsIn good
end

variable (K : StrandKit)

/-- The value of a strip at mark zero is the strip value of the inner tree. -/
theorem StrandTree.val_strip_eq (W : Word) (c : StrandTree) :
    (fun p y => (StrandTree.strip W c).val K p 0 y) =
      stripVal K.q K.pass W (c.word K).length (fun p y => c.val K p 0 y) := by
  funext p y
  simp only [StrandTree.val, stripVal]

/-- The value of a forest at mark zero splits the index between the head and the rest. -/
theorem StrandForest.val_cons_eq (t : StrandTree) (rest : StrandForest) :
    (fun p y => (StrandForest.cons t rest).val K p 0 y) =
      (fun p y => t.val K p 0 (y.take (t.word K).length) * rest.val K p 0 (y.drop (t.word K).length)) := by
  funext p y
  simp only [StrandForest.val]

section Left

variable {H : Matrix (Fin K.q) (Fin K.q) ℂ} (hH : H.IsHadamard) {hR : Blocks ℂ} {letters decs : List ℕ}
  (MR : MagicBlocks K.dim letters K.q hR)
  (mateR : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, hR (x.1, !x.2) j i a b = hR x i j b a)
  (dec : ∀ d ∈ decs, OppSquareL K.q H K.dim hR (K.decWord d) (K.decEntry d))

include hH MR mateR dec in
mutual
/-- **Every grown decoder of `A_L` has the opposite square** (for Lemma 14.8), when its strip words carry the
source cube. -/
theorem StrandTree.oppSquareL : ∀ (t : StrandTree), t.marks = 0 → t.Uses letters decs →
    t.StripsIn (fun W => WordCube K.dim K.q K.pass hR W (sOne H) (sOne H)) →
    OppSquareL K.q H K.dim hR (t.word K) (fun p y => t.val K p 0 y)
  | .copy cs, hm, hu, hs => by
      have hw : (StrandTree.copy cs).word K = cs.word K := by simp only [StrandTree.word]
      have hv : (fun p y => (StrandTree.copy cs).val K p 0 y) = (fun p y => cs.val K p 0 y) := by
        funext p y; simp only [StrandTree.val]
      have hm' : cs.marks = 0 := by simpa only [StrandTree.marks] using hm
      have hu' : cs.Uses letters decs := by simpa only [StrandTree.Uses] using hu
      have hs' : cs.StripsIn (fun W => WordCube K.dim K.q K.pass hR W (sOne H) (sOne H)) := by
        simpa only [StrandTree.StripsIn] using hs
      rw [hw, hv]
      exact StrandForest.oppSquareL cs hm' hu' hs'
  | .strip W c, hm, hu, hs => by
      have hw : (StrandTree.strip W c).word K = WordNode.dualWord W ++ (c.word K ++ W) := by
        simp only [StrandTree.word]
      have hm' : c.marks = 0 := by simpa only [StrandTree.marks] using hm
      have hu' : MagicBlocks.OnWord letters W ∧ c.Uses letters decs := by simpa only [StrandTree.Uses] using hu
      have hs' : WordCube K.dim K.q K.pass hR W (sOne H) (sOne H) ∧
          c.StripsIn (fun W => WordCube K.dim K.q K.pass hR W (sOne H) (sOne H)) := by
        simpa only [StrandTree.StripsIn] using hs
      rw [hw, StrandTree.val_strip_eq K W c]
      exact oppSquareL_strip hH MR mateR hu'.1 hs'.1 (StrandTree.oppSquareL c hm' hu'.2 hs'.2)
  | .decoder d, _, hu, _ => by
      have hw : (StrandTree.decoder d).word K = K.decWord d := by simp only [StrandTree.word]
      have hv : (fun p y => (StrandTree.decoder d).val K p 0 y) = K.decEntry d := by
        funext p y; simp only [StrandTree.val]
      have hu' : d ∈ decs := by simpa only [StrandTree.Uses] using hu
      rw [hw, hv]
      exact dec d hu'
  | .mark, hm, _, _ => absurd hm (by simp [StrandTree.marks])

/-- Every forest of grown decoders of `A_L` has the opposite square of its COPY product. -/
theorem StrandForest.oppSquareL : ∀ (cs : StrandForest), cs.marks = 0 → cs.Uses letters decs →
    cs.StripsIn (fun W => WordCube K.dim K.q K.pass hR W (sOne H) (sOne H)) →
    OppSquareL K.q H K.dim hR (cs.word K) (fun p y => cs.val K p 0 y)
  | .nil, _, _, _ => by
      have hw : StrandForest.nil.word K = [] := by simp only [StrandForest.word]
      have hv : (fun p y => StrandForest.nil.val K p 0 y) = (fun _ _ => 1) := by
        funext p y; simp only [StrandForest.val]
      rw [hw, hv]
      exact oppSquareL_nil hH K.dim hR
  | .cons t rest, hm, hu, hs => by
      have ht : t.marks = 0 := by simp only [StrandForest.marks] at hm; omega
      have hr : rest.marks = 0 := by simp only [StrandForest.marks] at hm; omega
      have hu' : t.Uses letters decs ∧ rest.Uses letters decs := by simpa only [StrandForest.Uses] using hu
      have hs' : t.StripsIn (fun W => WordCube K.dim K.q K.pass hR W (sOne H) (sOne H)) ∧
          rest.StripsIn (fun W => WordCube K.dim K.q K.pass hR W (sOne H) (sOne H)) := by
        simpa only [StrandForest.StripsIn] using hs
      have hw : (StrandForest.cons t rest).word K = t.word K ++ rest.word K := by simp only [StrandForest.word]
      rw [hw, StrandForest.val_cons_eq K t rest]
      exact oppSquareL_append hH K.dim (StrandTree.oppSquareL t ht hu'.1 hs'.1)
        (StrandForest.oppSquareL rest hr hu'.2 hs'.2)
end

end Left

section Right

variable {H : Matrix (Fin K.q) (Fin K.q) ℂ} (hH : H.IsHadamard) {hL : Blocks ℂ} {letters decs : List ℕ}
  (ML : MagicBlocks K.dim letters K.q hL)
  (mateL : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, hL (x.1, !x.2) j i a b = hL x i j b a)
  (dec : ∀ d ∈ decs, OppSquareR K.q H K.dim hL (K.decWord d) (K.decEntry d))

include hH ML mateL dec in
mutual
/-- **Every grown decoder of `A_R` has the opposite square** (for Lemma 14.8), when its strip words carry the
source cube. -/
theorem StrandTree.oppSquareR : ∀ (t : StrandTree), t.marks = 0 → t.Uses letters decs →
    t.StripsIn (fun W => WordCube K.dim K.q hL K.pass W (sOne H) (sOne H)) →
    OppSquareR K.q H K.dim hL (t.word K) (fun p y => t.val K p 0 y)
  | .copy cs, hm, hu, hs => by
      have hw : (StrandTree.copy cs).word K = cs.word K := by simp only [StrandTree.word]
      have hv : (fun p y => (StrandTree.copy cs).val K p 0 y) = (fun p y => cs.val K p 0 y) := by
        funext p y; simp only [StrandTree.val]
      have hm' : cs.marks = 0 := by simpa only [StrandTree.marks] using hm
      have hu' : cs.Uses letters decs := by simpa only [StrandTree.Uses] using hu
      have hs' : cs.StripsIn (fun W => WordCube K.dim K.q hL K.pass W (sOne H) (sOne H)) := by
        simpa only [StrandTree.StripsIn] using hs
      rw [hw, hv]
      exact StrandForest.oppSquareR cs hm' hu' hs'
  | .strip W c, hm, hu, hs => by
      have hw : (StrandTree.strip W c).word K = WordNode.dualWord W ++ (c.word K ++ W) := by
        simp only [StrandTree.word]
      have hm' : c.marks = 0 := by simpa only [StrandTree.marks] using hm
      have hu' : MagicBlocks.OnWord letters W ∧ c.Uses letters decs := by simpa only [StrandTree.Uses] using hu
      have hs' : WordCube K.dim K.q hL K.pass W (sOne H) (sOne H) ∧
          c.StripsIn (fun W => WordCube K.dim K.q hL K.pass W (sOne H) (sOne H)) := by
        simpa only [StrandTree.StripsIn] using hs
      rw [hw, StrandTree.val_strip_eq K W c]
      exact oppSquareR_strip hH ML mateL hu'.1 hs'.1 (StrandTree.oppSquareR c hm' hu'.2 hs'.2)
  | .decoder d, _, hu, _ => by
      have hw : (StrandTree.decoder d).word K = K.decWord d := by simp only [StrandTree.word]
      have hv : (fun p y => (StrandTree.decoder d).val K p 0 y) = K.decEntry d := by
        funext p y; simp only [StrandTree.val]
      have hu' : d ∈ decs := by simpa only [StrandTree.Uses] using hu
      rw [hw, hv]
      exact dec d hu'
  | .mark, hm, _, _ => absurd hm (by simp [StrandTree.marks])

/-- Every forest of grown decoders of `A_R` has the opposite square of its COPY product. -/
theorem StrandForest.oppSquareR : ∀ (cs : StrandForest), cs.marks = 0 → cs.Uses letters decs →
    cs.StripsIn (fun W => WordCube K.dim K.q hL K.pass W (sOne H) (sOne H)) →
    OppSquareR K.q H K.dim hL (cs.word K) (fun p y => cs.val K p 0 y)
  | .nil, _, _, _ => by
      have hw : StrandForest.nil.word K = [] := by simp only [StrandForest.word]
      have hv : (fun p y => StrandForest.nil.val K p 0 y) = (fun _ _ => 1) := by
        funext p y; simp only [StrandForest.val]
      rw [hw, hv]
      exact oppSquareR_nil hH K.dim hL
  | .cons t rest, hm, hu, hs => by
      have ht : t.marks = 0 := by simp only [StrandForest.marks] at hm; omega
      have hr : rest.marks = 0 := by simp only [StrandForest.marks] at hm; omega
      have hu' : t.Uses letters decs ∧ rest.Uses letters decs := by simpa only [StrandForest.Uses] using hu
      have hs' : t.StripsIn (fun W => WordCube K.dim K.q hL K.pass W (sOne H) (sOne H)) ∧
          rest.StripsIn (fun W => WordCube K.dim K.q hL K.pass W (sOne H) (sOne H)) := by
        simpa only [StrandForest.StripsIn] using hs
      have hw : (StrandForest.cons t rest).word K = t.word K ++ rest.word K := by simp only [StrandForest.word]
      rw [hw, StrandForest.val_cons_eq K t rest]
      exact oppSquareR_append hH K.dim (StrandTree.oppSquareR t ht hu'.1 hs'.1)
        (StrandForest.oppSquareR rest hr hu'.2 hs'.2)
end

end Right

end SymPlGH.Decision.Even.Open
