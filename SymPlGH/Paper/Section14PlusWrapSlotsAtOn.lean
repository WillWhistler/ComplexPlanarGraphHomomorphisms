module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapDiscDiag
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapKinds
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFrontKinds

/-!
# The slots at the two ends of a wrap by one letter from the wires of its cup, at a closed text (Lemma 14.36, Rule 2)

At any closed expansion `c` over a word program `ws` with one label per run (`PlusOneStart`) and the names of the runs
`plusHiddenName` (the names `plusRouteHidOn` of a closed text): the number of the left end moved back by the list of the
wrapped disc is the number `j` of the right end, and the two readers of the cup read `j`
(`plusWrap1_slots_of_wires_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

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

local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => ws
local notation "𝐜𝐭" => c
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
local notation "𝐯𝐬" => varLetters (𝐜𝐭) 0 0
local notation "𝐜𝐡" => LetterChainOK (𝐰) (plusPasses (𝐰)) (𝐜𝐭)

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐕" => WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1 (𝐜𝐭)
  (List.ofFn (plusCodes (𝐰) hE z))
local notation "𝐡" => plusHiddenName ws hE (plusDiscTurns ws hE) z
local notation "𝐧" => plusPresNum (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 4000000

local notation "𝐰𝐄" => plusWrap1E X (routeTyping X) (concExtra X) x ed
local notation "𝐰𝐌" => plusWrap1EM X (routeTyping X) (concExtra X) x ed'
local notation "𝐚" => plusLo X (routeTyping X) (concExtra X) x
local notation "𝐛" => plusLo X (routeTyping X) (concExtra X) (dualLetter x)
local notation "𝐋" => leftLift (𝐓𝐋𝐔).σ [𝐚] (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐛]) ρ)
local notation "𝐀𝐱" => (𝐓𝐋𝐔).lo (𝐋) (𝐚)
local notation "𝐢" => (𝐧) iC (𝐚)
local notation "𝐣" => (𝐧) jC (𝐛)
local notation "𝐛₁" => offAt E p + 13
local notation "𝐛₂" => offAt E p + 16


/-- **The slots at the two ends of a wrap by one letter from the wires of its cup, at a closed expansion** (Lemma
14.51, in the proof of Lemma 14.36): with the numbers `i` and `j` of the two ends read at the coordinates `fr[0]` and
`fr[1 + |vd|]` of the front, the number `i` moved back by the list of the wrapped disc is `j`, and the readers of the
cup at the offset of the wrap plus `13` and `16` read `j`. -/
theorem plusWrap1_slots_of_wires_on (hone : PlusOneStart X (𝐰) (𝐜𝐭)) {words : List GroupWordNode} {z : 𝒵}
    (hz : plusInv (le_refl _) (𝐗) (𝐰) hE words z)
    (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)}
    {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (hD : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE))) p W o ρ)
    {u : ℕ × ℕ} {m : ℕ} (hm : (𝐰𝐜)[m]? = some (offAt E p + 13)) (hm' : (𝐰𝐜)[m+1]? = some (offAt E p + 16))
    (hu : (u, m) ∈ 𝐓𝐬) (hu' : (u, m+1) ∈ 𝐓𝐬)
    {a : ℕ × ℕ} {k : ℕ} {s : List (FlowStep × Bool)} (ha : (a, k) ∈ 𝐯𝐬) (hs : (𝐜𝐡) a s u)
    {fr : List ℕ}
    (hL : ∃ w, (𝐕) u w (moveAtEquiv (R := 𝐃) (Expr.top ed (lab z).2.2.2.2.2.2.2.1) ((𝐓𝐋𝐔).lo
        (leftLift (𝐓𝐋𝐔).σ [𝐚] (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐛]) ρ)) (𝐚))) ∧
      ∃ n, (𝐰𝐜)[n]? = some (fr.getD 0 0) ∧ (w, n) ∈ 𝐓𝐬)
    (hR : ∃ w, (𝐕) u w 1 ∧ ∃ n, (𝐰𝐜)[n]? = some (fr.getD (1 + vd.length) 0) ∧ (w, n) ∈ 𝐓𝐬)
    (hfk : FrontKinds (𝐓𝐋𝐔) E 1 ρ ([𝐚] ++ (vd ++ [𝐛])) fr) :
    ((𝐃).readerAct (Expr.top ed (lab z).2.2.2.2.2.2.2.1)⁻¹
        ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [𝐚] (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐛]) ρ)) (𝐚))
        (finCongr ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐚] (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐛]) ρ)) (𝐚)).symm
          ((𝐧) (fr.getD 0 0) (𝐚)))).val = ((𝐧) (fr.getD (1 + vd.length) 0) (𝐛)).val ∧
      ((𝐧) (offAt E p + 13) (𝐚)).val = ((𝐧) (fr.getD (1 + vd.length) 0) (𝐛)).val ∧
      ((𝐧) (offAt E p + 16) (𝐛)).val = ((𝐧) (fr.getD (1 + vd.length) 0) (𝐛)).val := by
  obtain ⟨w, hw, n, hn, hv⟩ := hL
  obtain ⟨w', hw', n', hn', hv'⟩ := hR
  obtain ⟨-, -, hk₁, hk₂⟩ := plusWrap1_root_kinds_at X hD
  obtain ⟨⟨l₃, hk₃⟩, ⟨l₄, hk₄⟩⟩ := plusWrap1_front_kinds X hfk
  have H := plusWrap1_disc_diag X hone hz x ed hD ed ((𝐔).labelsToMirrors (𝐰𝐄) (lab z)) rfl
    (Expr.top ed (lab z).2.2.2.2.2.2.2.1) ha hs hm hm' hn hn' hu hu' hv hv' hw hw' hk₁ hk₂ hk₃ hk₄
  obtain ⟨h13, h16⟩ := plusWrap1_vals_of_gate (hE := hE) (plusHiddenName ws hE (plusDiscTurns ws hE)) x ed hD z ed
    ((𝐔).labelsToMirrors (𝐰𝐄) (lab z)) rfl
  exact ⟨H.1, h13.symm.trans H.2.1, h16.symm.trans H.2.2.1⟩

end SymPlGH.Paper.Section14Record
