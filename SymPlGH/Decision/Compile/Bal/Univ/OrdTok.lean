module

public import SymPlGH.Decision.Compile.Bal.Univ.SentAll

/-!
# Symbolic ordinary values read from tokens

Lemma 43.1, computing the list. The symbolic ordinary value of a diagram expression
(`Univ.sov`) is a catamorphism (`oAlg`) whose words are carried as their tokens in `D, D̄` and their
sizes (`wtk`); read from the postfix tokens of a diagram by the stack fold of the algebra, it gives the
symbolic value of the decoded expression (`otok_eq`). Likewise the symbolic action on the coordinates
of a word is a catamorphism of its tokens (`factT_eq`). These forms are the ones computed by programs.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Run

/-- Words on data: tokens of a word in `D, D̄` and its size. -/
abbrev WD := List ℕ × ℕ

/-- The tokens of a word in `D, D̄` (letters `0` for `D`, `1` for `D̄`). -/
def tB (X : Word Bool) : List ℕ := encW (wE X)

/-- The coding `tB` is injective. -/
theorem tB_injective : Function.Injective tB := fun X Y h => by
  have := congrArg (fun l => wB (decW l)) h
  simpa [tB, decW_encW, wB_wE] using this

/-- The empty word on data. -/
def eD : WD := ([0], 1)
/-- A letter number on data in dimension `n`. -/
def lD (n c : ℕ) : WD := if c < 2 then ([c + 2], n) else ([0], 1)
/-- The product of two words on data. -/
def nD (a b : WD) : WD := (a.1 ++ b.1 ++ [1], a.2 * b.2)

/-- A word in `D, D̄` on data. -/
def wdat (n : ℕ) (X : Word Bool) : WD := (tB X, sz n X)

/-- The word fold of the word data is the word data of the decoded word. -/
theorem wcata_wdat (n : ℕ) : ∀ W : Word ℕ, Prog.wcata eD (lD n) nD W = wdat n (wB W)
  | .empty => rfl
  | .letter c => by
    rcases c with _ | _ | c <;> rfl
  | .tensor U V => by
    simp only [Prog.wcata, wcata_wdat n U, wcata_wdat n V]
    rfl

/-- The word on data of word tokens. -/
def wtk (n : ℕ) (u : List ℕ) : WD := Prog.wcata eD (lD n) nD (decW u)

/-- The word token data of a code `u` is the word data of the decoded word. -/
theorem wtk_eq (n : ℕ) (u : List ℕ) : wtk n u = wdat n (wB (decW u)) := wcata_wdat n _

/-- Values on data. -/
abbrev VD := Option (WD × WD × SM)

/-- **The algebra of symbolic ordinary values on data**, the generators read from the list `VL`. -/
def oAlg (n : ℕ) (gs : GenL) (VL : List SM) : TAlg WD VD where
  idT w := some (w, w, idS w.2)
  compT F G := match F, G with
    | some (U, V, F), some (V', W, G) => if V.1 = V'.1 then some (U, W, mulS W.2 V.2 U.2 G F) else none
    | _, _ => none
  tensT F G := match F, G with
    | some (U, V, F), some (U', V', G) => some (nD U U', nD V V', kronS V.2 U.2 V'.2 U'.2 F G)
    | _, _ => none
  adjT F := F.map fun r => (r.2.1, r.1, adjS r.2.1.2 r.1.2 r.2.2)
  assocT U V W := some (nD (nD U V) W, nD U (nD V W), idS (U.2 * (V.2 * W.2)))
  assocIT U V W := some (nD U (nD V W), nD (nD U V) W, idS (U.2 * (V.2 * W.2)))
  luT U := some (nD eD U, U, idS U.2)
  luIT U := some (U, nD eD U, idS U.2)
  ruT U := some (nD U eD, U, idS U.2)
  ruIT U := some (U, nD U eD, idS U.2)
  genT k := if k < gs.length then
    some (wtk n (gs.getD k ([], [], 0)).1, wtk n (gs.getD k ([], [], 0)).2.1, VL.getD k []) else none

/-- A typed symbolic value on data. -/
def encV (n : ℕ) (r : Word Bool × Word Bool × SM) : WD × WD × SM := (wdat n r.1, wdat n r.2.1, r.2.2)

/-- **The catamorphism of the algebra on data is the symbolic ordinary value.** -/
theorem cata_sov (n : ℕ) (gs : GenL) (VL : List SM) : ∀ t : UTm,
    (oAlg n gs VL).cata (Prog.wcata eD (lD n) nD) t = (sov n gs (fun k => VL.getD k []) t).map (encV n)
  | .id W => by simp only [TAlg.cata, sov, wcata_wdat, Option.map_some]; rfl
  | .comp f g => by
    rw [TAlg.cata, cata_sov n gs VL f, cata_sov n gs VL g, sov]
    rcases sov n gs (fun k => VL.getD k []) f with _ | ⟨U, V, F⟩ <;>
      rcases sov n gs (fun k => VL.getD k []) g with _ | ⟨V', W, G⟩
    · rfl
    · rfl
    · rfl
    · show (if tB V = tB V' then _ else none) = Option.map _ (if V = V' then _ else none)
      by_cases h : V = V'
      · subst h; rw [ite_of rfl, ite_of rfl]; rfl
      · rw [ite_of_not (fun h' => h (tB_injective h')), ite_of_not h]; rfl
  | .tensor f g => by
    rw [TAlg.cata, cata_sov n gs VL f, cata_sov n gs VL g, sov]
    rcases sov n gs (fun k => VL.getD k []) f with _ | ⟨U, V, F⟩ <;>
      rcases sov n gs (fun k => VL.getD k []) g with _ | ⟨U', V', G⟩ <;> rfl
  | .adj f => by
    rw [TAlg.cata, cata_sov n gs VL f, sov]
    rcases sov n gs (fun k => VL.getD k []) f with _ | ⟨U, V, F⟩ <;> rfl
  | .assoc U V W => by simp only [TAlg.cata, sov, wcata_wdat, Option.map_some]; rfl
  | .assocI U V W => by simp only [TAlg.cata, sov, wcata_wdat, Option.map_some]; rfl
  | .lu U => by simp only [TAlg.cata, sov, wcata_wdat, Option.map_some]; rfl
  | .luI U => by simp only [TAlg.cata, sov, wcata_wdat, Option.map_some]; rfl
  | .ru U => by simp only [TAlg.cata, sov, wcata_wdat, Option.map_some]; rfl
  | .ruI U => by simp only [TAlg.cata, sov, wcata_wdat, Option.map_some]; rfl
  | .gen k => by
    show (if k < gs.length then _ else none) = Option.map _ (if k < gs.length then _ else none)
    by_cases hk : k < gs.length
    · rw [ite_of hk, ite_of hk]
      simp only [Option.map_some, encV, wtk_eq, gsrc, gtgt]
    · rw [ite_of_not hk, ite_of_not hk]; rfl

/-- The symbolic value read from the tokens of a diagram, on data. -/
def otok (n : ℕ) (gs : GenL) (VL : List SM) (l : List ℕ) : VD :=
  ((oAlg n gs VL).decA eD (lD n) nD l).bind id

/-- The token ordinary value of a list is the encoded symbolic ordinary value of its decoded term. -/
theorem otok_eq (n : ℕ) (gs : GenL) (VL : List SM) (l : List ℕ) :
    otok n gs VL l = ((decT l).bind (sov n gs fun k => VL.getD k [])).map (encV n) := by
  rw [otok, TAlg.decA_eq]
  rcases decT l with _ | u
  · rfl
  · show (oAlg n gs VL).cata _ u = _
    rw [cata_sov]; rfl

/-- The symbolic value of a token list between `X` and `Y` on data, `[]` otherwise. -/
def pvT (n : ℕ) (gs : GenL) (VL : List SM) (X Y : Word Bool) (l : List ℕ) : SM :=
  match otok n gs VL l with
  | some (U, V, S) => if U.1 = tB X ∧ V.1 = tB Y then S else []
  | none => []

/-- The token form of the presentation values is the symbolic presentation values. -/
theorem pvT_eq (n : ℕ) (gs : GenL) (VL : List SM) (X Y : Word Bool) (l : List ℕ) :
    pvT n gs VL X Y l = pvS gs X Y n (fun k => VL.getD k []) l := by
  unfold pvT pvS
  rw [otok_eq]
  rcases (decT l).bind (sov n gs fun k => VL.getD k []) with _ | ⟨X', Y', S⟩
  · rfl
  · simp only [Option.map_some, encV, wdat]
    by_cases h : X' = X ∧ Y' = Y
    · rw [ite_of h, ite_of ⟨by rw [h.1], by rw [h.2]⟩]
    · rw [ite_of_not h, ite_of_not fun h' => h ⟨tB_injective h'.1, tB_injective h'.2⟩]

/-- The symbolic action on the coordinates of a word, read from its tokens: size and matrix. -/
def factT (n : ℕ) (U : SM) (u : List ℕ) : ℕ × SM :=
  Prog.wcata ((1 : ℕ), idS 1)
    (fun c => if c = 0 then (n, boxS n n U)
      else if c = 1 then (n, tab n n fun i j => CP.conj (getE U i j)) else ((1 : ℕ), idS 1))
    (fun a b => (a.1 * b.1, kronS a.1 a.1 b.1 b.1 a.2 b.2)) (decW u)

/-- The token form of the factorization at a code is the size and the symbolic factorization of the
    decoded word. -/
theorem factT_eq (n : ℕ) (U : SM) (u : List ℕ) :
    factT n U u = (sz n (wB (decW u)), factS n U (wB (decW u))) := by
  unfold factT
  generalize decW u = W
  induction W with
  | empty => rfl
  | letter c => rcases c with _ | _ | c <;> rfl
  | tensor V W ihV ihW =>
    simp only [Prog.wcata, ihV, ihW]
    rfl

end SymPlGH.Decision.Compile.Bal.Univ
