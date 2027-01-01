module

public import SymPlGH.Even.Direct.Route.RouteHandleTablesL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafShapes

/-!
# The keys of the leaves read at named letters

Lemma 14.37, at the lifts of the letters (Section 14).

The table of the leaves at the lifts is read at the shape keys of the leaves over the untyped word program. A leaf
whose tokens carry names of the datum (`TokNamed`) has port words over the finitely many letters with those names
(`portWords_named`), and the shape keys of the leaves with an expansion over such port words are finitely many, with
bounded words, variables, word nodes and output words (`exists_leafKeysAt`, read at the port words of the leaf only).
The letters with names of the datum are finitely many (`finite_namedLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (dualWord_eq PB NB BB lensOf WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits letterBits slotBits permsBits peBits)

/-! ## The port words of a leaf at named letters -/

section Named

variable {n : ℕ} {S : CouponSignature n}

/-- The letters with names of the datum are finitely many. -/
theorem finite_namedLetters (names : List ℕ) : {a : Letter | a.1 ∈ names}.Finite := by
  refine ((names.toFinset.finite_toSet).prod (Set.finite_univ (α := Bool))).subset ?_
  intro a ha
  exact ⟨List.mem_toFinset.mpr ha, Set.mem_univ _⟩

/-- **The port word of a node with named letters has named letters**, in both orientations. -/
theorem portWordAt_named {names : List ℕ} {ws : WordProgram} {p : ℕ × Bool}
    (h : ∀ a ∈ ws.word p.1, a.1 ∈ names) : ∀ a ∈ portWordAt ws p, a.1 ∈ names := by
  intro a ha
  unfold portWordAt at ha
  split_ifs at ha
  · rw [dualWord_eq] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact h b (List.mem_reverse.mp hb)
  · exact h a ha

/-- **The port words of an expression whose tokens carry names of the datum have named letters.** -/
theorem portWords_named {names : List ℕ} {ws : WordProgram} :
    ∀ c : CExpr S, (∀ t ∈ c.tokens, TokNamed names ws t) →
      ∀ p ∈ CExpr.portWords ws c, (∀ a ∈ p.1, a.1 ∈ names) ∧ ∀ a ∈ p.2, a.1 ∈ names
  | .table l s t, h, p, hp => by
      simp only [CExpr.portWords, List.mem_singleton] at hp
      subst hp
      obtain ⟨h1, h2⟩ := h (2, l, s, t) (by simp [CExpr.tokens]) (by norm_num) (by norm_num)
      exact ⟨portWordAt_named h1, portWordAt_named (h2 rfl)⟩
  | .identity w, h, p, hp => by
      simp only [CExpr.portWords, List.mem_singleton] at hp
      subst hp
      obtain ⟨h1, -⟩ := h (3, 0, w, (0, false)) (by simp [CExpr.tokens]) (by norm_num) (by norm_num)
      exact ⟨portWordAt_named h1, fun _ h => absurd h List.not_mem_nil⟩
  | .cup w, h, p, hp => by
      simp only [CExpr.portWords, List.mem_singleton] at hp
      subst hp
      obtain ⟨h1, -⟩ := h (4, 0, w, (0, false)) (by simp [CExpr.tokens]) (by norm_num) (by norm_num)
      exact ⟨portWordAt_named h1, fun _ h => absurd h List.not_mem_nil⟩
  | .cap w, h, p, hp => by
      simp only [CExpr.portWords, List.mem_singleton] at hp
      subst hp
      obtain ⟨h1, -⟩ := h (5, 0, w, (0, false)) (by simp [CExpr.tokens]) (by norm_num) (by norm_num)
      exact ⟨portWordAt_named h1, fun _ h => absurd h List.not_mem_nil⟩
  | .comp f g, h, p, hp => by
      simp only [CExpr.portWords, List.mem_append] at hp
      rcases hp with hp | hp
      · exact portWords_named f (fun t ht => h t (by simp [CExpr.tokens, ht])) p hp
      · exact portWords_named g (fun t ht => h t (by simp [CExpr.tokens, ht])) p hp
  | .tensor f g, h, p, hp => by
      simp only [CExpr.portWords, List.mem_append] at hp
      rcases hp with hp | hp
      · exact portWords_named f (fun t ht => h t (by simp [CExpr.tokens, ht])) p hp
      · exact portWords_named g (fun t ht => h t (by simp [CExpr.tokens, ht])) p hp
  | .occ _, _, p, hp => by simp [CExpr.portWords] at hp
  | .read _, _, p, hp => by simp [CExpr.portWords] at hp
  | .select _, _, p, hp => by simp [CExpr.portWords] at hp

end Named

/-! ## The island equation at named letters -/

section Route

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)
  (hr : ∀ a, RT.readerCount a ≤ d) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ) (wp : CExpr R₀.signature → List ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (KLE : List (ℕ × Word × Word)) (KLF : List (List CToken × List (Word × Word))) (NV NW KT KO K : ℕ)
  (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b))) (far dualL : Fin R₀.letters → Fin R₀.letters)
  (letterP₀ : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (wlP : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters)) (Kg : ℕ)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (sF sD : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry)
  (idLEL : List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons
local notation "UW" => uWinLP Tb LB Gl R₀ H d routeDecProgram K
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT K UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl R₀ H d Pt K T un act eS lift far dualL letterP₀
  (EvenProg.capPortTabProgram K (nextCapL nextPort K)) wlP (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB Kg gateEL)
  (idTabPL Pt LB eS idEL) (idLTabPL Pt LB Kg idLEL) (gateWBL Pt LB Kg gateEL) (idWBL Pt LB idEL) UW

end Route

/-! ## At the relifting algebra -/

section RouteR

local notation "RExpr" => SymPlGH.Evaluation.Odd.Record.Expr

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)
  (hr : ∀ a, RT.readerCount a ≤ d) (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ) (wp : CExpr R₀.signature → List ℕ)
  (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ) (P₁ : DecoProgram)
  (D₀ : DecoReading R₀) (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H → M.LMat)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : RExpr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (KLE : List (ℕ × Word × Word)) (KLF : List (List CToken × List (Word × Word))) (NV NW KT KO K : ℕ)
  (eS : BitEncoding (Σ b : Fin R₀.letters, Fin (readers b))) (far dualL : Fin R₀.letters → Fin R₀.letters)
  (letterP₀ : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (wlP : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters)) (Kg : ℕ)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (sF sD : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → (Σ b : Fin R₀.letters, Fin (readers b)))
  (gateEL : Fin R₀.letters → List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)
  (idEL : (Σ b : Fin R₀.letters, Fin (readers b)) → RT.Perms → H → H → Fin M.blocks → Pt.Entry)
  (idLEL : List (Fin R₀.letters) → H → RT.Perms → H → Pt.LEntry)

local notation "PT" => typedDecoProgram T X.letterOf tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD X.letterOf tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
local notation "UW" => uWinLP Tb LB Gl R₀ H d routeDecProgram K
local notation "LOCP" => EvenProg.locHPKL Tb LB Gl R₀ H d hr Pt code hrL X wt Cons lift ty lmatL KLE KT K UW
local notation "STRP" => EvenProg.stripVPKL Tb LB Gl R₀ H d Pt K T un act eS lift far dualL letterP₀
  (EvenProg.capPortTabProgram K (nextCapL nextPort K)) wlP (slotMapProgram eS sF) (slotMapProgram eS sD) (gateTabPL Pt LB Kg gateEL)
  (idTabPL Pt LB eS idEL) (idLTabPL Pt LB Kg idLEL) (gateWBL Pt LB Kg gateEL) (idWBL Pt LB idEL) UW

end RouteR

end SymPlGH.Record.Direct
