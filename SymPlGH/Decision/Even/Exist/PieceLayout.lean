module

public import SymPlGH.Decision.Even.CertPieces

/-!
# The pieces of an even certificate at the replay table

Section 42 and Theorem 42.1, the physical pieces. They are `A_L`, `A_R` with coordinate COPY, their
dualities, the strips in both
orientations and the field, current and constant decoders, with the trees of physical pieces,
in the conventions of the piece roles (`PRoles`): the mark kind is `A_L`, the kind of `A_R`
is the second kind, the two orientations of a table letter `x` are the remainders `nN + 2x` and `nN + 2x + 1` after
the `nN` names, and the pieces are, on each shore, the COPY, its unit and its counit, the strips of every oriented
table letter, and one decoder piece for every listed decoder (`pieceTags`).

* `pieceRem`, `pieceRoles`: the remainders of the oriented letters and the piece roles.
* `pieceTags_cover_copy`, `pieceTags_cover_strip`, `pieceTags_cover_dec`: the tags cover the COPY pieces, the
  strips and the decoders required by the piece checks.
* `pieceRoles_rem`: the remainder of an oriented letter read from the roles.
* `pcLaws_of_pieces`: the laws of the pieces at these roles, from the shapes and tensors of the pieces of the tags.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open SymPlGH.Record.Direct

/-- The remainder of an oriented table letter, after the `nN` names. -/
def pieceRem (nN : ℕ) (a : Letter) : ℕ := nN + 2 * a.1 + if a.2 then 1 else 0

/-- **The tags of the pieces**: on each shore the COPY (`0`), its unit (`1`) and counit (`4`), the strips (`2`) of
the `n` table letters in both orientations, and the decoder pieces (`3`) of the listed decoders. -/
def pieceTags (n : ℕ) (decs : List RoleDecoder) : List PTag :=
  ([false, true].flatMap fun sh => [(0, sh, 0, false), (1, sh, 0, false), (4, sh, 0, false)]) ++
  ([false, true].flatMap fun sh => (List.range n).flatMap fun x => [false, true].map fun b => (2, sh, x, b)) ++
  ((List.range decs.length).map fun j => (3, (decs.getD j default).2.1, j, false))

/-- **The piece roles**: the kind `1` of `A_R`, the remainders of the oriented letters and the tags. -/
def pieceRoles (nN n : ℕ) (decs : List RoleDecoder) : PRoles :=
  (1, (List.range n).map (fun x => (pieceRem nN (x, false), pieceRem nN (x, true))), pieceTags n decs)

/-- The remainder of a letter below `n` in the piece roles is its piece remainder. -/
theorem pieceRoles_rem (nN n : ℕ) (decs : List RoleDecoder) {x : ℕ} (hx : x < n) (b : Bool) :
    (pieceRoles nN n decs).rem (x, b) = pieceRem nN (x, b) := by
  have h : ((List.range n).map (fun x => (pieceRem nN (x, false), pieceRem nN (x, true)))).getD x (0, 0) =
      (pieceRem nN (x, false), pieceRem nN (x, true)) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, List.getElem_range]
  cases b
  · show ((List.map (fun x => (pieceRem nN (x, false), pieceRem nN (x, true))) (List.range n)).getD x (0, 0)).1 =
      pieceRem nN (x, false)
    rw [h]
  · show ((List.map (fun x => (pieceRem nN (x, false), pieceRem nN (x, true))) (List.range n)).getD x (0, 0)).2 =
      pieceRem nN (x, true)
    rw [h]

/-- For each copy kind `f ∈ {0, 1, 4}` and shore, some piece tag has that kind and shore. -/
theorem pieceTags_cover_copy (n : ℕ) (decs : List RoleDecoder) (sh : Bool) (f : ℕ) (hf : f ∈ [0, 1, 4]) :
    ∃ t ∈ pieceTags n decs, t.1 = f ∧ t.2.1 = sh := by
  refine ⟨(f, sh, 0, false), ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> cases sh <;> simp [pieceTags]

/-- Every strip tag of a letter below `n` is a piece tag. -/
theorem pieceTags_cover_strip (n : ℕ) (decs : List RoleDecoder) (sh : Bool) {x : ℕ} (hx : x < n) (b : Bool) :
    (2, sh, x, b) ∈ pieceTags n decs := by
  simp only [pieceTags, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  refine .inl (.inr ⟨sh, by cases sh <;> simp, x, hx, b, by cases b <;> simp, rfl⟩)

/-- Every decoder tag is a piece tag. -/
theorem pieceTags_cover_dec (n : ℕ) (decs : List RoleDecoder) {j : ℕ} (hj : j < decs.length) :
    (3, (decs.getD j default).2.1, j, false) ∈ pieceTags n decs := by
  simp only [pieceTags, List.mem_append, List.mem_map, List.mem_range]
  exact .inr ⟨j, hj, rfl⟩

/-- There are `6 + 4n + |decs|` piece tags. -/
theorem length_pieceTags (n : ℕ) (decs : List RoleDecoder) :
    (pieceTags n decs).length = 6 + 4 * n + decs.length := by
  simp [pieceTags, List.length_flatMap]
  ring

/-- **The laws of the pieces at the piece roles of the table** (Section 42, (PC1)–(PC5); Theorem 42.1): the kind of
`A_R`, the remainders of the oriented letters and the coverage of the COPY pieces, strips and decoders hold by the
choice of the roles and of the remainders; the shapes and the tensors of the pieces are those of their tags. -/
theorem pcLaws_of_pieces {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles} (nN : ℕ)
    (hkind : 1 < lay.kinds.length ∧ lay.kd 1 = lay.P)
    (hrem : ∀ x < R.letters.length, ∀ b, pieceRem nN (x, b) < s.nrem ∧ s.dim (pieceRem nN (x, b)) = R.dim x)
    (hlen : lay.pieces.length = (pieceTags R.letters.length R.decoders).length)
    (hshape : ∀ i < lay.pieces.length, ((lay.pieces.getD i default).1, (lay.pieces.getD i default).2.1) =
      pieceShape lay R (pieceRoles nN R.letters.length R.decoders) ((pieceRoles nN R.letters.length R.decoders).tag i))
    (hcopy2 : ∀ i < lay.pieces.length, ((pieceRoles nN R.letters.length R.decoders).tag i).1 = 0 →
      ∀ c₁ < lay.P, ∀ c₂ < lay.P, ∀ p < lay.P,
        pcT s lay A i (c₁ * lay.P + c₂) p = if c₁ = p ∧ c₂ = p then 1 else 0)
    (hcopy0 : ∀ i < lay.pieces.length, ((pieceRoles nN R.letters.length R.decoders).tag i).1 = 1 →
      ∀ p < lay.P, pcT s lay A i 0 p = 1)
    (hstrip : ∀ i < lay.pieces.length, ((pieceRoles nN R.letters.length R.decoders).tag i).1 = 2 →
      ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1 < R.letters.length ∧
      ∀ a < R.dim ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1, ∀ l < lay.P,
        ∀ c < R.dim ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1, ∀ p < lay.P,
          pcT s lay A i (a * lay.P * R.dim ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1 +
              l * R.dim ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1 + c) p =
            star (passR s lay A R ((pieceRoles nN R.letters.length R.decoders).tag i).2.1
              (((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1,
                ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.2) p l a c))
    (hdec : ∀ i < lay.pieces.length, ((pieceRoles nN R.letters.length R.decoders).tag i).1 = 3 →
      ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1 < R.decoders.length ∧
      (R.decoders.getD ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1 default).2.1 =
        ((pieceRoles nN R.letters.length R.decoders).tag i).2.1 ∧
      ∀ z < wdim R (R.decoders.getD ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1 default).2.2.1,
        ∀ p < lay.P, pcT s lay A i z p = star ((evenAug s lay).mat A
          (R.decoders.getD ((pieceRoles nN R.letters.length R.decoders).tag i).2.2.1 default).2.2.2 p z))
    (hcounit : ∀ i < lay.pieces.length, ((pieceRoles nN R.letters.length R.decoders).tag i).1 = 4 →
      ∀ p < lay.P, pcT s lay A i p 0 = 1) :
    PcLaws s lay R (pieceRoles nN R.letters.length R.decoders) A where
  kindR := hkind
  rem x hx b := by rw [pieceRoles_rem nN _ _ hx b]; exact hrem x hx b
  tagged := hlen.symm
  shape := hshape
  copy2 := hcopy2
  copy0 := hcopy0
  strip := hstrip
  dec := hdec
  counit := hcounit
  coverCopy sh f hf := pieceTags_cover_copy _ _ sh f hf
  coverStrip sh x hx b := pieceTags_cover_strip _ _ sh hx b
  coverDec j hj := pieceTags_cover_dec _ _ hj

end SymPlGH.Decision.Even.Exist
