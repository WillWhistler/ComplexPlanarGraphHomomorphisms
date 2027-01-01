module

public import SymPlGH.Paper.Section14PlusFoldEnvCls
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsOffsets

/-!
# The names of the leaves matched into a class, as a program (proof of Lemma 14.36)

The names of a leaf `Y` of the program whose matching carries the summand of a key into its class (`leafNames`) depend
on the leaf only through its letter, when the matchings of the leaves are those of their letters: they are then read
off one finite table at the letter and the key (`leafNamesP`, `leafNamesP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB)

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {Ω K : Type} [Fintype Ω] [Fintype K] {G Nm Off : Type} [Fintype G] [Fintype Nm] [Fintype Off]
  (cls : Ω → K) (g : Fin n → Nm → Off → Ω → Ω) {I : Type} {eI : BitEncoding I}
  (letterP : Program (I × ℕ) (Fin n) (prodBitEncoding eI NB) (finBitEncoding n))

/-- **The names of the leaves matched into the class of a key**, as a program: one finite table at the letter of the
leaf and the key. -/
def leafNamesP : Program ((I × ℕ) × (G × Off × Ω × K)) (List Nm)
    (prodBitEncoding (prodBitEncoding eI NB) (finTypeBits (G × Off × Ω × K))) (listBitEncoding (finTypeBits Nm)) :=
  (ofFiniteDomain (prodBitEncoding (finBitEncoding n) (finTypeBits (G × Off × Ω × K)))
      (listBitEncoding (finTypeBits Nm))
      fun p : Fin n × (G × Off × Ω × K) => leafNames (G := G) cls (fun _ => g p.1) 0 p.2).comp
    ((letterP.comp (projectFirst _ _)).fanout (projectSecond _ _))

/-- **The program computes the names of the leaf matched into the class of the key**, when the matching of every leaf
is that of its letter. -/
theorem leafNamesP_run (lm : ℕ → Nm → Off → Ω → Ω) (letterOf : ℕ → Fin n) (x : I)
    (hl : ∀ Y, letterP.run (x, Y) = letterOf Y) (hlm : ∀ Y, lm Y = g (letterOf Y)) (Y : ℕ)
    (κ : G × Off × Ω × K) :
    (leafNamesP cls g letterP).run ((x, Y), κ) = leafNames (G := G) cls lm Y κ := by
  simp only [leafNamesP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, hl]
  unfold leafNames
  rw [hlm]

end SymPlGH.Paper.Section14Record
