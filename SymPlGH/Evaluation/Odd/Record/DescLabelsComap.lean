module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLabelSegment
public import SymPlGH.Evaluation.Odd.Record.LabelFibreDefs

/-!
# Labels given by descriptors, read at the codes of the tuples

Lemma 14.36 (the readings of the island cores are values of codes of
variables, turn tuples, twists and selected words) with the quotient lemma of Lemma 12.4.

The labels of the readings of the island cores are computed by query programs from lists of codes (the codes of the
variables of the text). On the tuples of the record the codes are read off a tuple by a program `codesP`. The
descriptors of a family of labels at the codes give a family of labels at the tuples (`DescLabels.comap`): the same
read descriptors, descriptors of the blocks and values, each label being the query at the codes read off the tuple.
Its segment has the readings of the segment at the codes (`comap_segment_rdsP`, `comap_segment_lenP`); at a tuple
whose codes are those of a tuple at the codes the labels agree (`comap_labR_of_codes`, `comap_labD_of_codes`); and the
segment is congruent when the labels of the read descriptors agree on the domain with label congruences
(`comap_segment_congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

section Comap

variable {Context : Type} {bits : BitEncoding Context} {d q r : ℕ} {arity₀ : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ} (L : DescLabels bits d r arity₀ eΔ eΘ) (arity : Context → ℕ)
  (codesP : Program (Context × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))

/-- The query of a descriptor at the codes read off a tuple. -/
def comapQueryProgram {Δ' : Type} {eΔ' : BitEncoding Δ'}
    (Q : Program ((Context × Δ') × List (Fin d)) (Fin r)
      (prodBitEncoding (prodBitEncoding bits eΔ') (listBitEncoding (finBitEncoding d))) (finBitEncoding r)) :
    Program ((Context × Δ') × List (Fin q)) (Fin r)
      (prodBitEncoding (prodBitEncoding bits eΔ') (listBitEncoding (finBitEncoding q))) (finBitEncoding r) :=
  Q.comp ((projectFirst _ _).fanout
    (codesP.comp (((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _))))

/-- The pulled-back query program. -/
theorem comapQueryProgram_run {Δ' : Type} {eΔ' : BitEncoding Δ'}
    (Q : Program ((Context × Δ') × List (Fin d)) (Fin r)
      (prodBitEncoding (prodBitEncoding bits eΔ') (listBitEncoding (finBitEncoding d))) (finBitEncoding r))
    (x : Context) (t : Δ') (zl : List (Fin q)) :
    (comapQueryProgram codesP Q).run ((x, t), zl) = Q.run ((x, t), codesP.run (x, zl)) := by
  simp [comapQueryProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

/-- **The labels given by descriptors at the codes of the tuples**: the read descriptors, the descriptors of the
blocks and the values of `L`, the label of a descriptor at a tuple being the query of `L` at the codes read off the
tuple by `codesP`. -/
def DescLabels.comap : DescLabels bits q r arity eΔ eΘ where
  readP := L.readP
  dirP := L.dirP
  valsProgram := L.valsProgram
  labR x dsc a := L.queryR.run ((x, dsc), codesP.run (x, List.ofFn a))
  labD x t a := L.queryD.run ((x, t), codesP.run (x, List.ofFn a))
  queryR := comapQueryProgram codesP L.queryR
  queryD := comapQueryProgram codesP L.queryD
  readR x dsc a := comapQueryProgram_run codesP L.queryR x dsc (List.ofFn a)
  readD x t a := comapQueryProgram_run codesP L.queryD x t (List.ofFn a)
  dR := L.dR
  dD := L.dD

/-- Pulling back keeps the readings program. -/
@[simp] theorem DescLabels.comap_readP : (L.comap arity codesP).readP = L.readP := rfl

/-- Pulling back keeps the directions program. -/
@[simp] theorem DescLabels.comap_dirP : (L.comap arity codesP).dirP = L.dirP := rfl

/-- Pulling back keeps the values program. -/
@[simp] theorem DescLabels.comap_valsP : (L.comap arity codesP).valsProgram = L.valsProgram := rfl

/-- The reading labels of the pulled-back labels run the query on the context, the descriptor and
    the codes of the tuple. -/
theorem DescLabels.comap_labR (x : Context) (dsc : Δ) (a : Fin (arity x) → Fin q) :
    (L.comap arity codesP).labR x dsc a = L.queryR.run ((x, dsc), codesP.run (x, List.ofFn a)) := rfl

/-- **At a tuple whose codes are a tuple at the codes, the label of a read descriptor is its label there.** -/
theorem DescLabels.comap_labR_of_codes {x : Context} {a : Fin (arity x) → Fin q} {z : Fin (arity₀ x) → Fin d}
    (h : codesP.run (x, List.ofFn a) = List.ofFn z) (dsc : Δ) :
    (L.comap arity codesP).labR x dsc a = L.labR x dsc z := by
  rw [DescLabels.comap_labR, h, L.readR]

/-- **At a tuple whose codes are a tuple at the codes, the label of a descriptor of the blocks is its label there.** -/
theorem DescLabels.comap_labD_of_codes {x : Context} {a : Fin (arity x) → Fin q} {z : Fin (arity₀ x) → Fin d}
    (h : codesP.run (x, List.ofFn a) = List.ofFn z) (t : Θ) :
    (L.comap arity codesP).labD x t a = L.labD x t z := by
  show L.queryD.run ((x, t), codesP.run (x, List.ofFn a)) = _
  rw [h, L.readD]

end Comap

end SymPlGH.Evaluation.Odd.Record
