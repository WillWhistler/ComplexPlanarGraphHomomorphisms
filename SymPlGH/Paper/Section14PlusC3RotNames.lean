module

public import SymPlGH.Paper.Section14PlusC3LegsOn

/-!
# The legs of the cap of the pairing of a rotation carry one name (Lemma 14.52, proof of Lemma 14.36)

The pairing of a rotation of `Y = x₀ … x_{n-1}` is the cap of the leaf ports of its letters (`capPorts`), one read cap
of one letter `x_j` at the position `rotCapPath Y j` (`capPorts_rotCapPath`). In its expansion (`rotCapE`) the two
legs of `x_j` are the mirrored coordinates `n-1-j` and `n+j` of `rotCoords`, at the coordinates `3` and `6` of the read
cap of `x_j` (`rotCoords_legs`). Each read cap of one letter has its two legs carried by one letter, so where that
letter is reached from the reader of a variable of the text the legs carry one name, and the legs of the pairing of a
rotation agree (`plusRotate_legsAgree_of_chains_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

attribute [local instance] Classical.propDecidable

/-- **The position of the read cap of the letter `j` in the pairing of a rotation**: past `j` composites to their
right, then the middle of the left factor (none at the last letter). -/
def rotCapPath : Word → ℕ → List Step
  | [], _ => []
  | [_], _ => []
  | _ :: _ :: _, 0 => [Step.compL, Step.tens_r, Step.tens_l]
  | _ :: y :: Y, j + 1 => Step.compR :: rotCapPath (y :: Y) j

theorem offAt_castSource' {n : ℕ} {S : CouponSignature n} {u u' v : List (Fin n)} (h : u = u')
    (e : Expr S u v) (p : List Step) : offAt (castSource h e) p = offAt e p := by
  subst h
  rfl

section Coords

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (D₀ : RecordDatum L) (lo : Letter → Fin D₀.letters)
  (hdual : ∀ a, lo (dualLetter a) = D₀.dual (lo a))

/-- **The legs of the letter `j` in the coordinates of the readers of the pairing of a rotation**: the mirrored
coordinates `n-1-j` and `n+j` of `rotCoords` are the coordinates `3` and `6` of the read cap of the letter `j`, at its
position `rotCapPath Y j` in `rotCapE`. -/
theorem rotCoords_legs : ∀ (Y : Word) (j : ℕ), j < Y.length →
    (rotCoords D₀ lo hdual Y)[Y.length - 1 - j]? = some (offAt (rotCapE D₀ lo hdual Y) (rotCapPath Y j) + 3) ∧
      (rotCoords D₀ lo hdual Y)[Y.length + j]? = some (offAt (rotCapE D₀ lo hdual Y) (rotCapPath Y j) + 6)
  | [], _, h => absurd h (by simp)
  | [x], 0, _ => by
      simp [rotCoords, rotCapPath, rotCapE, WordNode.dualWord, readsSlots]
      rfl
  | [x], j + 1, h => absurd h (by simp)
  | x :: y :: Y, 0, _ => by
      have hdl : (WordNode.dualWord (y :: Y)).length = (y :: Y).length := by simp [WordNode.dualWord]
      have hrl := length_rotCoords D₀ lo hdual (y :: Y)
      simp only [rotCoords, pairFront, rotCapPath, rotCapE, offAt, offAt_nil]
      have h1 : ((List.map (· + (1 + Expr.arity (Expr.tensor
          (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo))
          (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature ((y :: Y).map lo))))))
          (rotCoords D₀ lo hdual (y :: Y))).take (WordNode.dualWord (y :: Y)).length).length =
            (y :: Y).length := by
        simp only [List.length_take, List.length_map, hrl, hdl]; omega
      constructor
      · rw [List.getElem?_append_right (by rw [h1]; simp), List.getElem?_append_left (by
          rw [h1]; simp [WordNode.dualWord, readsSlots])]
        rw [h1]
        simp [WordNode.dualWord, readsSlots]
        omega
      · rw [List.getElem?_append_right (by rw [h1]; simp), List.getElem?_append_left (by
          rw [h1]; simp [WordNode.dualWord, readsSlots])]
        rw [h1]
        simp [WordNode.dualWord, readsSlots]
        omega
  | x :: y :: Y, j + 1, h => by
      have hj : j < (y :: Y).length := by simp at h ⊢; omega
      obtain ⟨ih1, ih2⟩ := rotCoords_legs (y :: Y) j hj
      have hdl : (WordNode.dualWord (y :: Y)).length = (y :: Y).length := by simp [WordNode.dualWord]
      have hrl := length_rotCoords D₀ lo hdual (y :: Y)
      simp only [rotCoords, pairFront, rotCapPath, rotCapE, offAt, offAt_castSource']
      have h1 : ((List.map (· + (1 + Expr.arity (Expr.tensor
          (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo))
          (Expr.tensor (readCap lo (letterCapOf lo hdual) [x]) (leafIdent D₀.signature ((y :: Y).map lo))))))
          (rotCoords D₀ lo hdual (y :: Y))).take (WordNode.dualWord (y :: Y)).length).length =
            (y :: Y).length := by
        simp only [List.length_take, List.length_map, hrl, hdl]; omega
      have hcs : ((readsSlots ((WordNode.dualWord [x] ++ [x]).map lo)).map
          (· + (Expr.arity (leafIdent D₀.signature ((WordNode.dualWord (y :: Y)).map lo)) + 4))).length = 2 := by
        simp [WordNode.dualWord, readsSlots]
      constructor
      · rw [show (x :: y :: Y).length - 1 - (j + 1) = (y :: Y).length - 1 - j by simp,
          List.getElem?_append_left (by rw [h1]; simp only [List.length_cons] at hj ⊢; omega),
          List.getElem?_take_of_lt (by rw [hdl]; simp only [List.length_cons] at hj ⊢; omega), List.getElem?_map,
          ih1, Option.map_some]
        simp only [Option.some.injEq, Expr.arity]
        omega
      · rw [List.getElem?_append_right (by rw [h1]; simp only [List.length_cons]; omega), h1,
          List.getElem?_append_right (by rw [hcs]; simp only [List.length_cons]; omega), hcs, List.getElem?_drop,
          List.getElem?_map, hdl,
          show (y :: Y).length + ((x :: y :: Y).length + (j + 1) - (y :: Y).length - 2) = (y :: Y).length + j by
            simp only [List.length_cons]; omega, ih2, Option.map_some]
        simp only [Option.some.injEq, Expr.arity]
        omega

end Coords

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

/-- **The read cap of the letter `j` stands at `rotCapPath Y j` in the cap of the leaf ports of `Y`.** -/
theorem capPorts_rotCapPath (wsr : WordProgram) : ∀ (Y : Word) (j : ℕ) (hj : j < Y.length),
    compressedSub ((𝐂).capPorts wsr (Section14Composite.leafPorts (𝐂) wsr Y)) (rotCapPath Y j) =
      some (.cap ((𝐂).leafAddr wsr (Y[j]), false))
  | [], _, h => absurd h (by simp)
  | [x], 0, _ => by simp [Section14Composite.leafPorts, PlusCatalogue.capPorts, rotCapPath, compressedSub]
  | [x], j + 1, h => absurd h (by simp)
  | x :: y :: Y, 0, _ => by simp [Section14Composite.leafPorts, PlusCatalogue.capPorts, rotCapPath, compressedSub]
  | x :: y :: Y, j + 1, h => by
      have ih := capPorts_rotCapPath wsr (y :: Y) j (by simp at h ⊢; omega)
      simp only [Section14Composite.leafPorts] at ih ⊢
      simpa [PlusCatalogue.capPorts, rotCapPath, compressedSub] using ih

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)} (z : 𝒵)

set_option maxHeartbeats 8000000 in
/-- **The legs of the cap of the pairing of a rotation agree at the names of the runs**, at any closed text (Lemma
14.52, the hypothesis of `c ≠ 0` at the pairing of a rotation): let a front be read off the labelling of the root at a
prefix of the coordinates of the pairing, the coordinates `rotTermCoords` of the readers of the expanded pairing of the
rotation of `Yr` inserted after the first `|Lm|` coordinates `fr`; let the cap of the leaf ports of `Yr` stand at the
position `p'` of the text, the word of the leaf port of every letter being that letter, and the coordinate of the read
cap of every letter `j` at `p' ++ rotCapPath Yr j` be its coordinate in the expression of the pairing at `o`; let the
readers at the coordinates of the pairing read its letters; and let the letter of every read cap be reached by a chain
from the reader of a variable, at one start per run. Then the part of the front at the pairing has agreeing legs. -/
theorem plusRotate_legsAgree_of_chains_on {S : CouponSignature (𝐔).letters}
    {mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K}
    {A : 𝐇 → Matrix (𝐃).Reg (𝐃).Reg (routeLetters X).K.K} {M : MoritaLines (𝐃) (𝐥𝐰)}
    (K : LoopCaps (𝐃) (𝐥𝐰) (𝐓𝐋𝐔) S mat A) (ρ l : 𝐇) (cb : Fin M.blocks)
    {pD : List (Fin (𝐔).letters)} (Lm Rm : List (Fin (𝐔).letters)) (Yr : Word)
    (eD : Expr (𝐔).signature pD (Lm ++ (rotWord (𝐔) 𝐥𝐨 Yr ++ Rm))) (o : ℕ)
    (tw : TSel (𝐫𝐝)) (fr : List ℕ) (m : ℕ)
    (h : TSelReadAt (valsAt E (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z)) tw
      ((pairFront Lm.length fr (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o)).take m))
    (hfr : Lm.length ≤ fr.length) (htw : Lm.length + (rotWord (𝐔) 𝐥𝐨 Yr).length ≤ tw.length)
    (hk : ∀ i (hi : i < (rotWord (𝐔) 𝐥𝐨 Yr).length),
      (Expr.kindIdx E).getD ((rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).getD i 0) 0 =
        ((rotWord (𝐔) 𝐥𝐨 Yr)[i]).succ)
    (hone : PlusOneStart X ws c) (wsr : WordProgram)
    (hword : ∀ x ∈ Yr, portWordAt ws ((𝐂).leafAddr wsr x, false) = [x]) {p' : List Step}
    (hp : compressedSub c p' = some ((𝐂).capPorts wsr (Section14Composite.leafPorts (𝐂) wsr Yr)))
    (hoff : ∀ j < Yr.length, offAt E (p' ++ rotCapPath Yr j) =
      Expr.arity eD + Expr.arity (leafIdent (𝐔).signature Lm) + 3 + o +
        offAt (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (rotCapPath Yr j))
    (hch : ∀ j < Yr.length, ∃ (a : ℕ × ℕ) (kv : ℕ) (s : List (FlowStep × Bool)),
      (a, kv) ∈ varLetters c 0 0 ∧ LetterChainOK ws (plusPasses ws) c a s (compressedBase c (p' ++ rotCapPath Yr j) 0, 0)) :
    LegsAgree K ρ (Yr.map 𝐥𝐨).reverse ((𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
      ((tw.drop Lm.length).take (rotWord (𝐔) 𝐥𝐨 Yr).length) l) cb := by
  have hrl := length_rotCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Yr
  have hrw : (rotWord (𝐔) 𝐥𝐨 Yr).length = 2 * Yr.length := by
    rw [rotWord_eq]; simp [WordNode.dualWord]; omega
  refine plusRotate_legsAgree_of_pres_on X _ z K ρ l cb Lm Rm Yr eD o tw fr m h hfr htw hk fun k hk' => ?_
  -- the letter `j = n-1-k` and its read cap
  have hj : Yr.length - 1 - k < Yr.length := by omega
  obtain ⟨hc1, hc2⟩ := rotCoords_legs (𝐔) 𝐥𝐨 (𝐡𝐝) Yr (Yr.length - 1 - k) hj
  rw [show Yr.length - 1 - (Yr.length - 1 - k) = k by omega] at hc1
  rw [show Yr.length + (Yr.length - 1 - k) = 2 * Yr.length - 1 - k by omega] at hc2
  have hg : ∀ i (v : ℕ), (rotCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Yr)[i]? = some v →
      (rotTermCoords (𝐔) 𝐥𝐨 (𝐡𝐝) Lm Rm Yr eD o).getD i 0 =
        v + (Expr.arity eD + Expr.arity (leafIdent (𝐔).signature Lm) + 3 + o) := by
    intro i v hv
    unfold rotTermCoords
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hv]
    rfl
  have hx : Yr[Yr.length - 1 - k] ∈ Yr := List.getElem_mem _
  have hcap := (compressedSub_append _ hp).trans (capPorts_rotCapPath X wsr Yr _ hj)
  have hw := hword _ hx
  obtain ⟨a, kv, s, ha, hs⟩ := hch _ hj
  have hk1 : 0 < (portWordAt ws ((𝐂).leafAddr wsr (Yr[Yr.length - 1 - k]), false)).length := by rw [hw]; simp
  have hb := hk k (by omega)
  have hb' := hk (2 * Yr.length - 1 - k) (by omega)
  rw [hg _ _ hc1] at hb ⊢
  rw [hg _ _ hc2] at hb' ⊢
  have hoffj := hoff _ hj
  have e1 : offAt (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (rotCapPath Yr (Yr.length - 1 - k)) + 3 +
      (Expr.arity eD + Expr.arity (leafIdent (𝐔).signature Lm) + 3 + o) =
        offAt E (p' ++ rotCapPath Yr (Yr.length - 1 - k)) + (3 * 0 + 3) := by omega
  have e2 : offAt (rotCapE (𝐔) 𝐥𝐨 (𝐡𝐝) Yr) (rotCapPath Yr (Yr.length - 1 - k)) + 6 +
      (Expr.arity eD + Expr.arity (leafIdent (𝐔).signature Lm) + 3 + o) =
        offAt E (p' ++ rotCapPath Yr (Yr.length - 1 - k)) +
          (3 * (2 * (portWordAt ws ((𝐂).leafAddr wsr (Yr[Yr.length - 1 - k]), false)).length - 1 - 0) + 3) := by
    rw [hw]; simp only [List.length_singleton]; omega
  rw [e1] at hb ⊢
  rw [e2] at hb' ⊢
  have hs' : LetterChainOK ws (plusPasses ws) c a s (compressedBase c (p' ++ rotCapPath Yr (Yr.length - 1 - k)) 0,
      (portWordAt ws ((𝐂).leafAddr wsr (Yr[Yr.length - 1 - k]), false)).length - 1 - 0) := by
    rw [hw]; exact hs
  exact plusCap_pres_mirror X z hone hcap hk1 ha hs' hb hb'

end SymPlGH.Paper.Section14Record
