module

public import SymPlGH.Evaluation.Ordinary.Palette.LinePassage
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerRoles
public import SymPlGH.Evaluation.Odd.TypedRealization

@[expose] public section

attribute [local simp] Function.swap

/-!
# The physical palette of the typed parity record and its realization in the class library

See Section 17.

**Letters** (`PLetter N = Option (CompiledLetter N)`): the compiled letters (the even strand `A`,
the odd strand `X` = `odd true` and its oriented dual `Xᵛ` = `odd false`, the field lines) and the
code letter `κ = none`. Dimensions (`pdim`): `n` for `A`, `X`, `Xᵛ`; `1` for a line; the number of
code atoms for `κ`. **Charts** into the words of the class library (`letterWord`, `iota`): `1` on
`A`; `j(x)(a, b) = [a = x] S̄(x, b) φ₀(b)` on the pair for `X` and its genuine mate
`jᵛ(x)(b, a) = [a = x] S(x, b) φ̄₀(b)` for `Xᵛ`, with `φ₀ = U conj W(r₀) / ‖W(r₀)‖`; the empty word
for a line; `codeIso` (`e_t = vec P_t / √d`) on the pair for `κ`.

**Generators** (`PalGen`): the compiled roles of correct parity (`RoleParity`: an even weight at an
even residue, an odd weight at an odd residue), the cup of two lines, the reader of the grade on `A`
and the reader of the total grade on `X`, `Xᵛ` (code leg on the left), the unit, the product and the
group law of the code, the code passage past every letter and past the code. The passage past a field
line is the transport of its field state, which permutes the code points by the code charge of the
line (Lemma 17.6, `lineCross`). Each generator `g` is
read as the compression `chart(Y)* host(g) chart(X)` of its host map (`host`) between even words.

**Realization** (`palette`, `paletteRealization`, `palette_realizes`): every host map is a multiple
of the reading of a diagram of the library alphabet of the class library, so the palette is a typed
realization in it, and with finite raw type its diagrams lie on finitely many rays at every
boundary (`palette_rays_finite`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open SymPlGH.Evaluation.Odd (TypedRealization)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

local notation "Ast" => (Word.letter () : Word Unit)
local notation "Pr" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

/-- The letters of the physical palette: the compiled letters and the code letter `none`. -/
abbrev PLetter (N : ℕ) := Option (CompiledLetter N)

/-- The word of the class library realizing a letter. -/
def letterWord {N : ℕ} : PLetter N → Word Unit
  | some .even => .letter ()
  | some (.odd _) => .tensor (.letter ()) (.letter ())
  | some (.line _ _) => .empty
  | none => .tensor (.letter ()) (.letter ())

/-- The right-nested word of a list of compiled letters. -/
def roleWord {N : ℕ} : List (CompiledLetter N) → Word (PLetter N)
  | [] => .empty
  | a :: w => .tensor (.letter (some a)) (roleWord w)

/-- **The parity of a role**: an even weight sits at an even residue, an odd weight and an odd leaf
at an odd residue (the compiled expression emits only these, `CompilerScan.centreEvent`). -/
def RoleParity {N : ℕ} {W : Type} : CompiledRole N W → Prop
  | .evenField r => Even r.val
  | .oddField r _ => Odd r.val
  | .oddLeaf r _ => Odd r.val
  | _ => True

/-- **The generators of the physical palette.** -/
inductive PalGen (N : ℕ) {W : Type} (words : W → List (LineLetter N)) :
    Word (PLetter N) → Word (PLetter N) → Type
  /-- A compiled role of correct parity, between its right-nested words. -/
  | role (k : CompiledRole N W) (hk : RoleParity k) :
      PalGen N words (roleWord k.input) (roleWord (CompiledRole.output words k))
  /-- The cup of a line and its dual line (Lemma 17.16): the line of the conjugate state, at the
  residue `-r` with the opposite orientation (`lineCross_dual`). -/
  | lineCup (ℓ : LineLetter N) :
      PalGen N words .empty (.tensor (.letter (some (.line ℓ.1 ℓ.2))) (.letter (some (.line (-ℓ.1) (!ℓ.2)))))
  /-- The reader of the grade on `A`, code leg on the left Lemma 17.15. -/
  | readA : PalGen N words (.letter (some .even)) (.tensor (.letter none) (.letter (some .even)))
  /-- The reader of the total grade on `X` or `Xᵛ`, code leg on the left Lemma 17.8. -/
  | readX (o : Bool) :
      PalGen N words (.letter (some (.odd o))) (.tensor (.letter none) (.letter (some (.odd o))))
  /-- The unit of the code. -/
  | kUnit : PalGen N words .empty (.letter none)
  /-- The product of the code. -/
  | kMul : PalGen N words (.tensor (.letter none) (.letter none)) (.letter none)
  /-- The group law of the code Lemma 17.15. -/
  | kAdd : PalGen N words (.tensor (.letter none) (.letter none)) (.letter none)
  /-- The passage of the code past a letter. -/
  | crossKY (a : CompiledLetter N) :
      PalGen N words (.tensor (.letter none) (.letter (some a))) (.tensor (.letter (some a)) (.letter none))
  /-- The passage of the code past the code. -/
  | crossKK : PalGen N words (.tensor (.letter none) (.letter none)) (.tensor (.letter none) (.letter none))

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)

/-- The dimensions of the letters. -/
def pdim : PLetter L.period → ℕ
  | some .even => L.order
  | some (.odd _) => L.order
  | some (.line _ _) => 1
  | none => P.code.split.blockCount

/-- **The charts of the letters.** -/
def iota : ∀ a : PLetter L.period, Matrix (Index (fun _ : Unit => L.order) (letterWord a)) (Fin (pdim P a)) ℂ
  | some .even => (1 : Matrix (Fin L.order) (Fin L.order) ℂ)
  | some (.odd true) => oddIso P.tri P.φ₀
  | some (.odd false) => oddDualIso P.tri P.φ₀
  | some (.line _ _) => fun _ _ => 1
  | none => codeIso P.atoms

/-- The letters with their dimensions only. -/
def dimAlphabet : Alphabet (PLetter L.period) where
  dim := pdim P
  Gen _ _ := Empty
  read g := g.elim

/-- The chart of each letter of the physical palette is an isometry. -/
theorem iota_iso : ∀ a, (iota P a)ᴴ * iota P a = 1
  | some .even => by
      change (1 : Matrix (Fin L.order) (Fin L.order) ℂ)ᴴ * (1 : Matrix (Fin L.order) (Fin L.order) ℂ) =
        (1 : Matrix (Fin L.order) (Fin L.order) ℂ)
      simp
  | some (.odd true) => oddIso_isometry P.tri P.φ₀_norm
  | some (.odd false) => oddDualIso_isometry P.tri P.φ₀_norm
  | some (.line _ _) => by
      change (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)ᴴ * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) =
        (1 : Matrix (Fin 1) (Fin 1) ℂ)
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
  | none => codeIso_isometry P.atoms

/-- The range projection of the chart of each letter is a multiple of the reading of a diagram of
    the class library. -/
theorem iota_range : ∀ a, ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (letterWord a) (letterWord a))
    (c : ℂ), iota P a * (iota P a)ᴴ = c • (libAlphabet (classLibrary L)).read' F
  | some .even => ⟨.id _, 1, by
      change (1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ)ᴴ =
        (1 : ℂ) • (1 : Matrix (Fin L.order) (Fin L.order) ℂ)
      simp⟩
  | some (.odd true) => by
      obtain ⟨d, c, h⟩ := P.splitTilde_rep.comp P.splitTilde_rep.adj
      exact ⟨d, c, (splitTilde_gram P.tri P.φ₀_norm).symm.trans h⟩
  | some (.odd false) => by
      obtain ⟨d, c, h⟩ := P.leftActDualTilde_rep.adj.comp P.leftActDualTilde_rep
      exact ⟨d, c, (leftActDualTilde_cogram P.tri P.φ₀_norm).symm.trans h⟩
  | some (.line _ _) => ⟨.id _, 1, by
      change (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)ᴴ =
        (1 : ℂ) • (1 : Matrix Unit Unit ℂ)
      ext i j
      simp [Matrix.mul_apply]⟩
  | none => P.codePK_rep

/-- The realization of the letters (the charts), before the generators. -/
def letterRealization : TypedRealization (dimAlphabet P) (libAlphabet (classLibrary L)) where
  letterWord := letterWord
  iota := iota P
  iso := iota_iso P
  range := iota_range P

/-- The realized word. -/
abbrev rw (X : Word (PLetter L.period)) : Word Unit := (letterRealization P).realize X

variable {W : Type} (words : W → List (LineLetter L.period))

/-- The weight vector of a residue. -/
abbrev wt (r : Fin L.period) : Fin L.order → ℂ := fun a => liftMoment L a r.val

/-- The coordinate of `A` in the realized word of a collected neutral block. -/
def blockA : ∀ l : List (LineLetter L.period),
    Index (fun _ : Unit => L.order) (rw P (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]))) →
      Fin L.order
  | [], y => y.1
  | _ :: l, y => blockA l y.2

/-- The host map of a collected neutral block: the identity of `A` beside the (empty) lines. -/
def blockHost (l : List (LineLetter L.period)) :
    Matrix (Index (fun _ : Unit => L.order) (rw P (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]))))
      (Fin L.order × Unit) ℂ :=
  Matrix.of fun y x => if blockA P l y = x.1 then 1 else 0

/-- **The host maps of the compiled roles** (for Lemma 17.16), between the realized words. -/
def roleHost : ∀ k : CompiledRole L.period W,
    Matrix (Index (fun _ : Unit => L.order) (rw P (roleWord (CompiledRole.output words k))))
      (Index (fun _ : Unit => L.order) (rw P (roleWord k.input))) ℂ
  | .root => retype (X := .empty) (Y := Ast) rfl rfl (unitMatrix (n := L.order))
  | .copy => retype (X := Ast) (Y := Pr) rfl rfl (copyMatrix (Fin L.order))
  | .counit => retype (X := Ast) (Y := .empty) rfl rfl (unitMatrix (n := L.order))ᴴ
  | .split true => retype (X := Pr) (Y := .tensor Pr Ast) rfl rfl (splitTilde P.tri P.φ₀)
  | .split false => retype (X := Pr) (Y := .tensor Pr Ast) rfl rfl (splitDualTilde (n := L.order))
  | .cup true => retype (X := Ast) (Y := .tensor Pr Pr) rfl rfl (cupTilde (n := L.order))
  | .cup false => retype (X := Ast) (Y := .tensor Pr Pr) rfl rfl (cupDualM P.tri P.φ₀)
  | .edge true => retype (X := Pr) (Y := Pr) rfl rfl (edgeTilde P.tri)
  | .edge false => retype (X := Pr) (Y := Pr) rfl rfl (edgeDualTilde P.tri)
  | .cap true => retype (X := .tensor Pr Pr) (Y := .empty) rfl rfl (capTilde (n := L.order))
  | .cap false => retype (X := .tensor Pr Pr) (Y := .empty) rfl rfl (capDualTilde (n := L.order))
  | .evenField r => retype (X := Ast) (Y := Ast) rfl rfl (diagW (wt r))
  | .oddField r true => retype (X := .tensor .empty Ast) (Y := Pr) rfl rfl
      ((splitTilde P.tri P.φ₀)ᴴ * (lineOdd P.tri P.φ₀ (wt r) ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)))
  | .oddField r false => retype (X := .tensor .empty Ast) (Y := Pr) rfl rfl
      ((splitDualTilde (n := L.order))ᴴ *
        (lineOddDual P.tri P.φ₀ (wt r) ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)))
  | .oddLeaf r true => retype (X := .tensor .empty Pr) (Y := .empty) rfl rfl
      (capDualTilde (n := L.order) *
        (lineOddDual P.tri P.φ₀ (wt r) ⊗ₖ (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)))
  | .oddLeaf r false => retype (X := .tensor .empty Pr) (Y := .empty) rfl rfl
      (capTilde (n := L.order) *
        (lineOdd P.tri P.φ₀ (wt r) ⊗ₖ (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)))
  | .exch _ _ => retype (X := Pr) (Y := Pr) rfl rfl (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ)
  | .swap _ _ => retype (X := .empty) (Y := .empty) rfl rfl (1 : Matrix Unit Unit ℂ)
  | .block w => blockHost P (words w)

/-- **The host maps of the generators.** -/
def host : ∀ {X Y : Word (PLetter L.period)}, PalGen L.period words X Y →
    Matrix (Index (fun _ : Unit => L.order) (rw P Y)) (Index (fun _ : Unit => L.order) (rw P X)) ℂ
  | _, _, .role k _ => roleHost P words k
  | _, _, .lineCup _ => retype (X := .empty) (Y := .empty) rfl rfl (1 : Matrix Unit Unit ℂ)
  | _, _, .readA => readAM P.atoms
  | _, _, .readX true => readXM P.tri P.atoms
  | _, _, .readX false => readXM P.tri P.atoms
  | _, _, .kUnit => classDiag (n := L.order)
  | _, _, .kMul => matProd (n := L.order)
  | _, _, .kAdd => addM P.tri
  | _, _, .crossKY .even => pairCrossM P.tri
  | _, _, .crossKY (.odd _) => crossPairM P.tri
  | _, _, .crossKY (.line r d) => retype (X := Pr) (Y := Pr) rfl rfl (lineCross P (r, d))
  | _, _, .crossKK => crossPairM P.tri

/-- The compression `A* H B`. -/
def compress {m m' n n' : Type} [Fintype m'] [Fintype n'] (A : Matrix m' m ℂ) (H : Matrix m' n' ℂ)
    (B : Matrix n' n ℂ) : Matrix m n ℂ := Aᴴ * H * B

/-- Compression is homogeneous in the compressed map. -/
theorem compress_smul {m m' n n' : Type} [Fintype m'] [Fintype n'] (A : Matrix m' m ℂ)
    (c : ℂ) (H : Matrix m' n' ℂ) (B : Matrix n' n ℂ) :
    compress A (c • H) B = c • (Aᴴ * H * B) := by
  rw [compress, Matrix.mul_smul, Matrix.smul_mul]

/-- **The physical palette**: each generator read as the compression of its host map by the
charts. -/
def palette : Alphabet (PLetter L.period) where
  dim := pdim P
  Gen := PalGen L.period words
  read {X Y} g := compress ((letterRealization P).chart Y) (host P words g) ((letterRealization P).chart X)

/-- **The charts as a typed realization of the palette in the class library.** -/
def paletteRealization : TypedRealization (palette P words) (libAlphabet (classLibrary L)) where
  letterWord := letterWord
  iota := iota P
  iso := iota_iso P
  range := iota_range P

/-- The host map of every block is represented in the class library. -/
theorem blockHost_rep : ∀ l : List (LineLetter L.period),
    LibRep (classLibrary L) (X := .tensor Ast .empty)
      (Y := rw P (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even]))) (blockHost P l)
  | [] => by
    have e : blockHost P ([] : List (LineLetter L.period)) =
        (1 : Matrix (Fin L.order × Unit) (Fin L.order × Unit) ℂ) := by
      ext ⟨a, u⟩ ⟨b, v⟩
      change (if (show Fin L.order from a) = b then (1 : ℂ) else 0) =
        (1 : Matrix (Fin L.order × Unit) (Fin L.order × Unit) ℂ) ((show Fin L.order from a), ()) (b, ())
      rw [Matrix.one_apply]
      exact if_congr ⟨fun h => by rw [h], fun h => congrArg Prod.fst h⟩ rfl rfl
    rw [e]
    exact LibRep.one (.tensor Ast .empty)
  | x :: l => by
    have e : blockHost P (x :: l) =
        (ofEquiv (Equiv.uniqueProd (Index (fun _ : Unit => L.order)
          (rw P (roleWord (l.map CompiledLetter.ofLine ++ [CompiledLetter.even])))) Unit))ᴴ *
          blockHost P l := by
      rw [ofEquiv_adj]
      refine Eq.trans ?_ (ofEquiv_mul _ _).symm
      rfl
    rw [e]
    exact (blockHost_rep l).comp (LibRep.unitL _).adj

/-- **Every host map is represented** in the class library. -/
theorem host_rep : ∀ {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y),
    LibRep (classLibrary L) (host P words g)
  | _, _, .role k hk => by
    have ok := P.ok
    have okL := P.ok.toLibOK
    cases k with
    | root => exact (unit_rep ok).retype okL (by rfl) (by rfl)
    | copy => exact (copy_rep ok).retype okL (by rfl) (by rfl)
    | counit => exact (unit_rep ok).adj.retype okL (by rfl) (by rfl)
    | split o =>
      cases o
      · exact (splitDualTilde_rep ok).retype okL (by rfl) (by rfl)
      · exact P.splitTilde_rep.retype okL (by rfl) (by rfl)
    | cup o =>
      cases o
      · exact (cupDualM_rep ok P.leftActDualTilde_rep).retype okL (by rfl) (by rfl)
      · exact (cupTilde_rep ok).retype okL (by rfl) (by rfl)
    | edge o =>
      cases o
      · exact (edgeDualTilde_rep ok).retype okL (by rfl) (by rfl)
      · exact (edgeTilde_rep ok).retype okL (by rfl) (by rfl)
    | cap o =>
      cases o
      · exact (capDualTilde_rep ok).retype okL (by rfl) (by rfl)
      · exact (capTilde_rep ok).retype okL (by rfl) (by rfl)
    | evenField r => exact (PaletteData.diagW_rep L P.hdiag hk).retype okL (by rfl) (by rfl)
    | oddField r o =>
      cases o
      · exact (((P.lineOddDual_rep hk r.isLt).kron (LibRep.one Ast)).comp
          (splitDualTilde_rep ok).adj).retype okL (by rfl) (by rfl)
      · exact (((P.lineOdd_rep hk).kron (LibRep.one Ast)).comp P.splitTilde_rep.adj).retype okL (by rfl) (by rfl)
    | oddLeaf r o =>
      cases o
      · exact (((P.lineOdd_rep hk).kron (LibRep.one Pr)).comp (capTilde_rep ok)).retype okL (by rfl) (by rfl)
      · exact (((P.lineOddDual_rep hk r.isLt).kron (LibRep.one Pr)).comp
          (capDualTilde_rep ok)).retype okL (by rfl) (by rfl)
    | exch _ _ => exact (LibRep.one Pr).retype okL (by rfl) (by rfl)
    | swap _ _ => exact (LibRep.one .empty).retype okL (by rfl) (by rfl)
    | block w => exact blockHost_rep P (words w)
  | _, _, .lineCup _ => (LibRep.one .empty).retype P.ok.toLibOK (by rfl) (by rfl)
  | _, _, .readA => readAM_rep P.ok P.codePK_rep
  | _, _, .readX true => readXM_rep P.ok P.codePK_rep
  | _, _, .readX false => readXM_rep P.ok P.codePK_rep
  | _, _, .kUnit => classDiag_rep P.ok
  | _, _, .kMul => matProd_rep P.ok
  | _, _, .kAdd => addM_rep P.ok
  | _, _, .crossKY .even => pairCrossM_rep P.ok
  | _, _, .crossKY (.odd _) => crossPairM_rep P.ok
  | _, _, .crossKY (.line r d) => (lineCross_rep P (r, d)).retype P.ok.toLibOK (by rfl) (by rfl)
  | _, _, .crossKK => crossPairM_rep P.ok

/-- Matrices on equal words are heterogeneously equal after transport. -/
theorem word_heq {RX RX₀ : Word Unit} {α : Type} [Fintype α] (h : RX = RX₀)
    {cX : Matrix (Index (fun _ : Unit => L.order) RX) α ℂ}
    {cX₀ : Matrix (Index (fun _ : Unit => L.order) RX₀) α ℂ} (hc : cX ≍ cX₀) :
    ∀ {RY RY₀ : Word Unit} {β : Type} [Fintype β] (_ : RY = RY₀)
      {cY : Matrix (Index (fun _ : Unit => L.order) RY) β ℂ}
      {cY₀ : Matrix (Index (fun _ : Unit => L.order) RY₀) β ℂ} (_ : cY ≍ cY₀),
      (cX ⊗ₖ cY : Matrix (Index (fun _ : Unit => L.order) (.tensor RX RY)) (α × β) ℂ) ≍
        (cX₀ ⊗ₖ cY₀ : Matrix (Index (fun _ : Unit => L.order) (.tensor RX₀ RY₀)) (α × β) ℂ) := by
  subst h
  cases hc
  intro RY RY₀ β _ h' cY cY₀ hc'
  subst h'
  cases hc'
  rfl

/-- The realization of the palette has the words and charts of the realization of its letters. -/
theorem realize_chart : ∀ X : Word (PLetter L.period),
    (paletteRealization P words).realize X = rw P X ∧
      (paletteRealization P words).chart X ≍ (letterRealization P).chart X
  | .empty => ⟨rfl, HEq.rfl⟩
  | .letter _ => ⟨rfl, HEq.rfl⟩
  | .tensor X Y => by
    obtain ⟨hX, cX⟩ := realize_chart X
    obtain ⟨hY, cY⟩ := realize_chart Y
    exact ⟨by
      change Word.tensor ((paletteRealization P words).realize X) ((paletteRealization P words).realize Y) =
        Word.tensor (rw P X) (rw P Y)
      rw [hX, hY], word_heq hX cX hY cY⟩

/-- Compressed readings transfer along equal words. -/
theorem transfer {RX RX₀ RY RY₀ : Word Unit} {α β : Type} [Fintype α] [Fintype β]
    (hX : RX = RX₀) (hY : RY = RY₀)
    {cX : Matrix (Index (fun _ : Unit => L.order) RX) α ℂ}
    {cX₀ : Matrix (Index (fun _ : Unit => L.order) RX₀) α ℂ} (hcX : cX ≍ cX₀)
    {cY : Matrix (Index (fun _ : Unit => L.order) RY) β ℂ}
    {cY₀ : Matrix (Index (fun _ : Unit => L.order) RY₀) β ℂ} (hcY : cY ≍ cY₀)
    (G : Matrix β α ℂ) (c : ℂ) (d₀ : Diagram (libAlphabet (classLibrary L)).Gen RX₀ RY₀)
    (hG : G = c • (cY₀ᴴ * libRead (classLibrary L) d₀ * cX₀)) :
    ∃ (d : Diagram (libAlphabet (classLibrary L)).Gen RX RY) (c' : ℂ),
      G = c' • (cYᴴ * libRead (classLibrary L) d * cX) := by
  subst hX hY
  cases hcX
  cases hcY
  exact ⟨d₀, c, hG⟩

/-- **The physical palette is realized in the placed class tensors** Lemmas 17.7 and 17.9 and Theorem 17.23: every
generator is a multiple of the compression of a diagram of the library alphabet of the class
library. -/
theorem palette_realizes : (paletteRealization P words).Realizes := by
  intro X Y g
  obtain ⟨d, c, h⟩ := host_rep P words g
  obtain ⟨hX, cX⟩ := realize_chart P words X
  obtain ⟨hY, cY⟩ := realize_chart P words Y
  refine transfer hX hY cX cY _ c d ?_
  change compress ((letterRealization P).chart Y) (host P words g) ((letterRealization P).chart X) = _
  rw [h]
  exact compress_smul _ _ _ _

end SymPlGH.Evaluation.Ordinary.Palette
