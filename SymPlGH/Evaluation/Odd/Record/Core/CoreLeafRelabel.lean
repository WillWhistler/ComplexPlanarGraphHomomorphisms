module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafComap
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripReads
public import SymPlGH.Evaluation.Odd.Record.DescLabelsComap

/-!
# The data of the block of an island core at other labels of its descriptors

Lemma 14.36, with the quotient lemma of Lemma 12.4.

The data of the block of an island core depend on the labels of the descriptors in the middle segment only through
the read descriptors, their values, the descriptors of the blocks and the labels on the domain; and on the support
and the output classes of the node only up to equivalence (`CoreLeafData.relabel`, `CoreLeafData.comap` at the
identity). The labels with the readings of the word subdivisions, at labels and a query of the readings read at the
codes of the tuples, have the read descriptors, values and descriptors of the blocks of the labels at the codes, and
at a tuple whose codes are a tuple at the codes their labels are the labels there (`withStrips_comap_labR`,
`withStrips_comap_labD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Relabel

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}

/-- **The data of the block of an island core at other labels of the descriptors** (Lemma 14.36): labels with the
same read descriptors, values and descriptors of the blocks, agreeing with the labels on the domain, and a support
and output classes of the node equivalent to those of the data (`CoreLeafData.comap` at the identity). -/
def CoreLeafData.relabel {W F : LabelSegment bits q r arity} {Kd : DescLabels bits q r arity eΔ eΘ}
    {D : (x : Context) → (Fin (arity x) → Fin q) → Prop} {x : Context} {pre : FoldDefs r} {nC : ℕ}
    {sv : Fin M.blocks → (Fin (arity x) → Fin q) → Prop} {ov : Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop}
    {blk : FoldDefs r}
    (Dt : CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := n) (S := S) (H := H) (readers := readers) (d := d)
      (mv := mv) W F Kd D x pre nC sv ov blk)
    (Kd' : DescLabels bits q r arity eΔ eΘ) (sv' : Fin M.blocks → (Fin (arity x) → Fin q) → Prop)
    (ov' : Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop)
    (hKr : Kd'.readP.run x = Kd.readP.run x) (hKv : Kd'.valsProgram.run = Kd.valsProgram.run)
    (hKd : Kd'.dirP.run x = Kd.dirP.run x)
    (hlabR : ∀ dsc a, D x a → Kd'.labR x dsc a = Kd.labR x dsc a)
    (hlabD : ∀ t a, D x a → Kd'.labD x t a = Kd.labD x t a)
    (hsv : ∀ col a, sv' col a ↔ sv col a) (hov : ∀ col K a, ov' col K a ↔ ov col K a) :
    CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := n) (S := S) (H := H) (readers := readers) (d := d)
      (mv := mv) W F Kd' D x pre nC sv' ov' blk :=
  Dt.comap W F Kd' D sv' ov' id (fun _ => Iff.rfl) rfl rfl rfl hKr hKv hKd
    (fun ℓ a ha => labelsLab_congr_desc W F hKr hKd (fun dsc => hlabR dsc a ha) (fun t => hlabD t a ha) ℓ)
    hlabR hlabD Dt.oc (fun _ _ _ _ => Iff.rfl) Dt.colMap (fun _ _ => rfl) Dt.dg (fun _ _ => Iff.rfl) Dt.op Dt.Hn
    hsv hov

end Relabel

section StripComap

variable {Context : Type} {bits : BitEncoding Context} {d q r : ℕ} {arity₀ arity : Context → ℕ} {Ξ Θ : Type}
  {eΞ : BitEncoding Ξ} {eΘ : BitEncoding Θ} (Lb : DescLabels bits d r arity₀ (readDescBits eΞ) eΘ)
  (codesP : Program (Context × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))
  (sP : Program Context (List (ℕ × ℕ × (Ξ × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (valsS : List (Fin r)) (stripLab : (x : Context) → ℕ → (Fin (arity₀ x) → Fin d) → Fin r)
  (stripQ : Program ((Context × ℕ) × List (Fin d)) (Fin r) (labelQueryBits bits d) (finBitEncoding r))
  (stripRead : ∀ x p (a : Fin (arity₀ x) → Fin d), stripQ.run ((x, p), List.ofFn a) = stripLab x p a)

end StripComap

end SymPlGH.Evaluation.Odd.Record
