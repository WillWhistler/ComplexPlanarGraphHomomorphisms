module

public import SymPlGH.Decision.Compile.Bal.Univ.Compat
public import SymPlGH.Decision.Compile.Flat
public import SymPlGH.Decision.Spaces.JointCriterion

/-!
# Diagram expressions and typed diagrams of the standard generators

Lemma 43.1: each diagram is a finite expression in the listed maps, identities,
composition, tensor and adjoint. A typed generator list `gs` determines a family `GG gs` of given
maps (the generators of type `0`) and, generator by generator, a standard generator of `Std (GG gs)`
(`stdAt`): the given map, a cup, or a flip. A well-typed diagram expression decodes to a typed diagram
(`decD`), and its flat value at any reading of the standard generators is the flat matrix of the
value of the decoded diagram (`ov_vtab`). Conversely every typed diagram is, up to its value, the
decoding of an expression (`exists_encD`), the caps being the adjoint cups.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile OrderedCoordinateMatrix
open scoped Matrix Kronecker

/-- The given maps of a typed generator list. -/
def GG (gs : GenL) (X Y : Word Bool) : Type :=
  {k : ℕ // k < gs.length ∧ gkind gs k = 0 ∧ gsrc gs k = X ∧ gtgt gs k = Y}

/-- The standard generator of the generator `k`. -/
def stdAt (gs : GenL) (k : ℕ) : Option (Σ X Y : Word Bool, Std (GG gs) X Y) :=
  if h : k < gs.length then
    if h0 : gkind gs k = 0 then some ⟨gsrc gs k, gtgt gs k, .given ⟨k, h, h0, rfl, rfl⟩⟩
    else if gkind gs k = 1 then some ⟨_, _, .coev true⟩
    else if gkind gs k = 2 then some ⟨_, _, .coev false⟩
    else if 5 ≤ gkind gs k then
      match gsrc gs k with
      | .tensor (.letter a) (.letter b) => some ⟨_, _, .flip a b⟩
      | _ => none
    else none
  else none

/-- Every generator is a standard generator between its own words. -/
def GsOK (gs : GenL) : Prop :=
  ∀ k < gs.length, ∃ d, stdAt gs k = some d ∧ d.1 = gsrc gs k ∧ d.2.1 = gtgt gs k

section Read

variable {gs : GenL} {n : ℕ} (cr : ∀ {X Y : Word Bool}, Std (GG gs) X Y → Word.Mat (fun _ : Bool => n) X Y)

/-- The flat generator table of a reading of the standard generators. -/
def vtab (k : ℕ) : FM :=
  match stdAt gs k with
  | some d => matFM (cr d.2.2)
  | none => 0

variable (gs) in
/-- **The typed diagram of an expression.** -/
def decD : UTm → Option (Σ X Y : Word Bool, Diagram (Std (GG gs)) X Y)
  | .id W => some ⟨wB W, wB W, .id _⟩
  | .comp f g => match decD f, decD g with
    | some ⟨U, V, F⟩, some ⟨V', W, G⟩ => if h : V = V' then some ⟨U, W, .comp (h ▸ F) G⟩ else none
    | _, _ => none
  | .tensor f g => match decD f, decD g with
    | some ⟨_, _, F⟩, some ⟨_, _, G⟩ => some ⟨_, _, .tensor F G⟩
    | _, _ => none
  | .adj f => (decD f).map fun d => ⟨_, _, .adjoint d.2.2⟩
  | .assoc U V W => some ⟨_, _, .assoc (wB U) (wB V) (wB W)⟩
  | .assocI U V W => some ⟨_, _, .adjoint (.assoc (wB U) (wB V) (wB W))⟩
  | .lu U => some ⟨_, _, .unitL (wB U)⟩
  | .luI U => some ⟨_, _, .adjoint (.unitL (wB U))⟩
  | .ru U => some ⟨_, _, .unitR (wB U)⟩
  | .ruI U => some ⟨_, _, .adjoint (.unitR (wB U))⟩
  | .gen k => (stdAt gs k).map fun d => ⟨_, _, .gen d.2.2⟩

/-- The flat value of a typed diagram. -/
def dval (d : Σ X Y : Word Bool, Diagram (Std (GG gs)) X Y) : Word Bool × Word Bool × FM :=
  (d.1, d.2.1, matFM ((reading (Std (GG gs)) cr).read' d.2.2))

/-- The flat matrix of the permutation matrix of the associator of words is the flat identity. -/
theorem matFM_assoc (X Y Z : Word Bool) :
    matFM (ofEquiv (Equiv.prodAssoc (Word.Index (fun _ : Bool => n) X) (Word.Index (fun _ : Bool => n) Y)
      (Word.Index (fun _ : Bool => n) Z)) : Word.Mat (fun _ : Bool => n) (.tensor (.tensor X Y) Z)
        (.tensor X (.tensor Y Z))) = fid (sz n X * (sz n Y * sz n Z)) :=
  matFM_ofEquiv _ (by simp [Nat.mul_assoc]) rfl fun ⟨⟨x, y⟩, z⟩ => flE_assoc _ _ _ x y z

/-- The flat matrix of the permutation matrix of the left unit of a word is the flat identity. -/
theorem matFM_unitL (X : Word Bool) :
    matFM (ofEquiv (Equiv.uniqueProd (Word.Index (fun _ : Bool => n) X) Unit) :
      Word.Mat (fun _ : Bool => n) (.tensor .empty X) X) = fid (sz n X) :=
  matFM_ofEquiv _ (by simp) rfl fun ⟨u, x⟩ => (flE_empty_left X u x).symm

/-- The flat matrix of the permutation matrix of the right unit of a word is the flat identity. -/
theorem matFM_unitR (X : Word Bool) :
    matFM (ofEquiv (Equiv.prodUnique (Word.Index (fun _ : Bool => n) X) Unit) :
      Word.Mat (fun _ : Bool => n) (.tensor X .empty) X) = fid (sz n X) :=
  matFM_ofEquiv _ (by simp) rfl fun ⟨x, u⟩ => (flE_empty_right X u x).symm

/-- **The flat value of an expression is the flat value of its typed diagram.** -/
theorem ov_vtab (hok : GsOK gs) : ∀ t : UTm,
    ov n gs (vtab cr) t = (decD gs t).map (dval cr)
  | .id W => by
    simp only [ovG, decD, Option.map_some, dval, Alphabet.read']
    rw [matFM_one]; rfl
  | .comp f g => by
    have hf := ov_vtab hok f
    have hg := ov_vtab hok g
    simp only [ovG, decD, hf, hg]
    rcases decD gs f with _ | ⟨U, V, F⟩ <;> rcases decD gs g with _ | ⟨V', W, G⟩
    · rfl
    · rfl
    · rfl
    · simp only [Option.map_some, dval]
      by_cases h : V = V'
      · subst h
        rw [ite_of rfl, dite_of rfl]
        simp only [Option.map_some, dval, Alphabet.read']
        rw [matFM_mul]; rfl
      · rw [ite_of_not h, dite_of_not h]; rfl
  | .tensor f g => by
    have hf := ov_vtab hok f
    have hg := ov_vtab hok g
    simp only [ovG, decD, hf, hg]
    rcases decD gs f with _ | ⟨U, V, F⟩ <;> rcases decD gs g with _ | ⟨U', V', G⟩
    · rfl
    · rfl
    · rfl
    · simp only [Option.map_some, dval, Alphabet.read']
      rw [matFM_kron]; rfl
  | .adj f => by
    have hf := ov_vtab hok f
    simp only [ovG, decD, hf]
    rcases decD gs f with _ | ⟨U, V, F⟩
    · rfl
    · simp only [Option.map_some, dval, Alphabet.read']
      rw [matFM_conjTranspose]; rfl
  | .assoc U V W => by
    simp only [ovG, decD, Option.map_some, dval, Alphabet.read']
    rw [matFM_assoc]; rfl
  | .assocI U V W => by
    simp only [ovG, decD, Option.map_some, dval, Alphabet.read']
    rw [matFM_conjTranspose, matFM_assoc]
    simp only [wsize_tensor]
    rw [show sz n (wB U) * sz n (wB V) * sz n (wB W) = sz n (wB U) * (sz n (wB V) * sz n (wB W)) from
      Nat.mul_assoc _ _ _, fadj_fid]; rfl
  | .lu U => by
    simp only [ovG, decD, Option.map_some, dval, Alphabet.read']
    rw [matFM_unitL]; rfl
  | .luI U => by
    simp only [ovG, decD, Option.map_some, dval, Alphabet.read']
    rw [matFM_conjTranspose, matFM_unitL]
    simp only [wsize_tensor, wsize_empty, Nat.one_mul]
    rw [fadj_fid]; rfl
  | .ru U => by
    simp only [ovG, decD, Option.map_some, dval, Alphabet.read']
    rw [matFM_unitR]; rfl
  | .ruI U => by
    simp only [ovG, decD, Option.map_some, dval, Alphabet.read']
    rw [matFM_conjTranspose, matFM_unitR]
    simp only [wsize_tensor, wsize_empty, Nat.mul_one]
    rw [fadj_fid]; rfl
  | .gen k => by
    simp only [ovG, decD]
    by_cases hk : k < gs.length
    · obtain ⟨d, hd, h1, h2⟩ := hok k hk
      rw [ite_of hk, hd]
      simp only [Option.map_some, dval, Alphabet.read', vtab, hd]
      rw [← h1, ← h2]
    · rw [ite_of_not hk]
      simp [stdAt, hk]

end Read

end SymPlGH.Decision.Compile.Bal.Univ
