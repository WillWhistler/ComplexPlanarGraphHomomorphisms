module

public import SymPlGH.Paper.Section14PlusCrossOwnChild
public import SymPlGH.Paper.Section14PlusWrapOwnPlace
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeFirst

/-! # Moving the right lifts of crossing entries through a cup insertion -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {W A H : Type} [Group H] {K : Kinds W A} {out : Term W A → H}
  {okA : A → Prop} {okW : List W → Prop}
  (hid : out (.ident []) = 1) (hcup : ∀ X, out (.atom (K.cup X)) = 1)
  (hmul : ∀ f g, out (.tensor f g) = out g * out f)
  (hins : ∀ (b : Body W A) n X, okW X → (∀ a ∈ (b.term K).parts, okA a) →
    out ((b.insertCup K n X).term K) = out (b.term K))

-- Both halves of the mutual proof pass all four hypotheses to one another.
set_option linter.unusedSectionVars false in
include hid hcup hmul hins in
mutual
/-- The position of a crossing entry is the path of the wrap or bend itself, even
when the insertion turns the bend into a wrap. Its lift does not change. -/
theorem Disc.insPos_tLift : ∀ (d : Disc W A) (n : ℕ) (X : List W) (l : H),
    okW X → (∀ b ∈ (d.term K).parts, okA b) → ∀ e ∈ d.family, e.1.str.isSome →
      tLift out ((d.insertCup K n X).term K) (d.insPos K n X e.2) l = tLift out (d.term K) e.2 l
  | d,n,X,l,hX,hok,e,he,hstr => by
    by_cases h0 : n = 0
    · rw [insertCup_ends d n X (.inl h0), insPos_start _ _ _ _ h0]
      simp [h0, Disc.term, Body.term, tLift, hid, permLift]
    by_cases h1 : (Disc.front K d).length ≤ n
    · rw [insertCup_ends d n X (.inr ⟨h0,h1⟩), insPos_end _ _ _ _ h0 h1]
      simp [h0, Disc.term, Body.term, tLift, hid, hcup, hmul, permLift]
    match d, h1, hok, he with
    | .local p none b, h1, hok, he =>
      rcases List.mem_cons.mp he with rfl | he
      · simp [Disc.str] at hstr
      simp only [Disc.insertCup, Disc.insPos, h0, h1, ite_false, Disc.term]
      exact Body.insPos_tLift b n X l hX hok e he hstr
    | .local p (some a) b, h1, hok, he =>
      rcases List.mem_cons.mp he with rfl | he
      · simp [Disc.str] at hstr
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      simp only [Disc.insertCup, Disc.insPos, h0, h1, ite_false, Disc.term, tLift]
      exact Body.insPos_tLift b n X l hX (fun a ha => hok a (by simp [Disc.term, Term.parts, ha])) z hz hstr
    | .wrap p Y chi d, h1, hok, he =>
      rcases List.mem_cons.mp he with rfl | he
      · simp [Disc.insertCup, Disc.insPos, h0, h1, tLift_nil]
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      simp only [Disc.insertCup, Disc.insPos, h0, h1, ite_false, Disc.term, List.cons_append,
        List.nil_append, tLift]
      exact Disc.insPos_tLift d (n-Y.length) X _ hX (fun a ha => hok a (by simp [Disc.term, Term.parts, ha])) z hz hstr
    | .bend Y, h1, _, he =>
      obtain rfl := List.mem_singleton.mp he
      simp [Disc.insertCup, Disc.insPos, h0, h1, tLift_nil]
    | .pairing d L Y R a, h1, hok, he =>
      rcases List.mem_cons.mp he with rfl | he
      · simp [Disc.str] at hstr
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      by_cases h2 : n ≤ L.length
      · simp only [Disc.insertCup, Disc.insPos, h0,h1,h2, ite_false, ite_true, Disc.term, tLift]
        exact Disc.insPos_tLift d n X l hX (fun a ha => hok a (by simp [Disc.term, Term.parts, ha])) z hz hstr
      · simp only [Disc.insertCup, Disc.insPos, h0,h1,h2, ite_false, Disc.term, tLift]
        exact Disc.insPos_tLift d (n+2*Y.length) X l hX (fun a ha => hok a (by simp [Disc.term, Term.parts, ha])) z hz hstr
    | .bendFront p d Y, h1, hok, he =>
      rcases List.mem_cons.mp he with rfl | he
      · simp [Disc.str] at hstr
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      simp only [Disc.insertCup, Disc.insPos, h0, h1, ite_false, Disc.term, tLift]
      exact Disc.insPos_tLift d n X _ hX (fun a ha => hok a (by simp [Disc.term, Term.parts, ha])) z hz hstr

theorem Body.insPos_tLift : ∀ (b : Body W A) (n : ℕ) (X : List W) (l : H),
    okW X → (∀ a ∈ (b.term K).parts, okA a) → ∀ e ∈ b.family, e.1.str.isSome →
      tLift out ((b.insertCup K n X).term K) (b.insPos K n X e.2) l = tLift out (b.term K) e.2 l
  | .nil,_,_,_,_,_,_,he,_ => by simp [Body.family] at he
  | .disc d r,n,X,l,hX,hok,e,he,hstr => by
    have hok' : ∀ a ∈ (r.term K).parts, okA a := fun a ha => hok a (by simp [Body.term, Term.parts, ha])
    rcases List.mem_append.mp he with he | he
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      by_cases h : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insPos, h, ite_true, Body.term, tLift]
        exact Disc.insPos_tLift d n X _ hX (fun a ha => hok a (by simp [Body.term, Term.parts, ha])) z hz hstr
      · simp only [Body.insertCup, Body.insPos, h, ite_false, Body.term, tLift, hins r _ _ hX hok']
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      by_cases h : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insPos, h, ite_true, Body.term, tLift]
      · simp only [Body.insertCup, Body.insPos, h, ite_false, Body.term, tLift]
        exact Body.insPos_tLift r _ X l hX hok' z hz hstr
  | .leg w r,n,X,l,hX,hok,e,he,hstr => by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    by_cases h : n < w.length ∨ (n = w.length ∧ r.headLeg)
    · simp only [Body.insertCup, Body.insPos, h, ite_true, Body.term, tLift]
    · simp only [Body.insertCup, Body.insPos, h, ite_false, Body.term, tLift]
      exact Body.insPos_tLift r _ X l hX (fun a ha => hok a (by simp [Body.term, Term.parts, ha])) z hz hstr
end

/-- Every entry of a covered family with the correct cardinality is the path
of some string-bearing disc. -/
theorem famSized_entry_path {κ : Type} {d : Disc W A} {es : List (List Step × List W × κ)}
    (hc : FamCovered d.family es) (hs : FamSized d.family es) {e} (he : e ∈ es) :
    ∃ a ∈ d.family, a.1.str.isSome ∧ a.2 = e.1 := by
  let keep : Disc W A × List Step → Bool := fun e => e.1.str.isSome
  have hn := nodup_discPrunedFamily (fun _ => false) d
  rw [discPrunedFamily_nopr] at hn
  have hnd : ((d.family.filter keep).map Prod.snd).Nodup :=
    hn.sublist ((List.filter_sublist (p := keep)).map _)
  have hsub : (d.family.filter keep).map Prod.snd ⊆ es.map Prod.fst := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨he, hkeep⟩ := List.mem_filter.mp he
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp hkeep
    obtain ⟨k, hk⟩ := hc e he S hS
    exact List.mem_map.mpr ⟨(e.2, S, k), hk, rfl⟩
  have hlen : (d.family.filter keep).length = es.length := by
    rw [← List.countP_eq_length_filter]
    exact hs
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le
    (by rw [List.length_map, List.length_map, hlen])
  have hm := hperm.mem_iff.mpr (List.mem_map_of_mem (f := Prod.fst) he)
  obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
  exact ⟨a, (List.mem_filter.mp ha).1, (List.mem_filter.mp ha).2, heq⟩

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m i o p a n : ℕ}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐅" => bandTLift Cat K r T
local notation "𝐓" => Record.plusD Cat K r
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐋" => Record.CrossEntryLift Cat K r T
local notation "𝐏" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))
local notation "𝐈" => Record.CrossEntryAt Cat K r leg cands T
local notation "𝐍" => Record.partsAt' Cat leg cands K r
local notation "𝐞" => Record.wrapEs' Cat K r leg cands
local notation "𝐩" => Record.childOff Cat K r i [Step.compL] o

section
variable {Cat K r T}

theorem crossEntry_insPos_lift
    (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
    {d : Disc Letter 𝐀} (hd : PartsDen Cat r.program (d.term 𝐊))
    {es : List GeomEntry} (hc : FamCovered d.family es) (hs : FamSized d.family es)
    {e : GeomEntry} (he : e ∈ es) {X : Word} (hX : Cat.Listed X) (n : ℕ) (l : H) :
    tLift 𝐨 ((d.insertCup 𝐊 n X).term 𝐊) (d.insPos 𝐊 n X e.1) l = tLift 𝐨 (d.term 𝐊) e.1 l := by
  classical
  obtain ⟨z,hz,hstr,heq⟩ := famSized_entry_path hc hs he
  rw [← heq]
  let code := (Fintype.equivFin RT.Perms).toEmbedding
  exact Disc.insPos_tLift (K := 𝐊) (out := 𝐨)
    (okA := fun a => a.kind = .bend → Cat.Listed a.tgt)
    (okW := Cat.Listed)
    (ins_id_empty Cat r.program T).2 (fun Y => (ins_cup_plain Cat r.program T hσ Y).2.1)
    (fun f g => outPC_tensor _ _)
    (fun b i Y hY hb => (InsAgree.bodyInsert (code := code) (act := fun _ a => a)
      Cat r.program (fun _ => rfl) (fun _ => rfl) hσ hY b i hb).output.symm)
    d n X l hX (fun a ha _ => (hd.1 a ha).2.2) z hz hstr

/-- Each block introduces a bend at the lift of its prefix in the original cup. -/
theorem Record.CrossEntryLift.insCups (h : PieceHyps Cat r.program dimE)
    (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
    {da : Disc Letter 𝐀} {n : ℕ} {Xs : List Word} {es : List GeomEntry}
    {kf : ℕ → OccKey} {l : H}
    (hv : da.Valid 𝐊) (hd : PartsDen Cat r.program (da.term 𝐊))
    (hp : da.Placeable 𝐊 n) (hn : n ≤ (da.front 𝐊).length)
    (hX : ∀ Y ∈ Xs, ∀ w ∈ Y, ¬ (𝐊).colour w)
    (hl : ∀ Y ∈ Xs, Cat.Listed Y ∧ Cat.Listed (WordNode.dualWord Y))
    (hc : FamCovered da.family es) (hs : FamSized da.family es)
    (hold : 𝐋 (da.term 𝐊) es l)
    (hnew : ∀ j < Xs.length, 𝐅 (bandKeyStart Cat K r (kf j)).1 (bandKeyStart Cat K r (kf j)).2
      (𝐏 (Xs.take j).flatten * permLift (𝐏 ((da.front 𝐊).drop n)) l)) :
    𝐋 ((da.insertCups 𝐊 n Xs).term 𝐊) (insCupsE 𝐊 da n Xs kf es) l := by
  induction Xs generalizing da n kf es with
  | nil => simpa only [Disc.insertCups, insCupsE] using hold
  | cons X Xs ih =>
    obtain ⟨hp', hn'⟩ := Disc.placeable_mid da n X hv hn hp
    have hv' := Disc.valid_insertCup da n X (hX X List.mem_cons_self) hv hp
    have hL := hl X List.mem_cons_self
    have hd' := (insertCup_typed_den h hv hd hp hL.1).2
    rw [Disc.insertCups, insCupsE]
    refine ih hv' hd' hp' hn' (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))
      (fun Y hY => hl Y (List.mem_cons_of_mem _ hY))
      (famCovered_insertCup hc) (famSized_insertCup hs) ?_ ?_
    · intro e he hne
      rcases List.mem_cons.mp he with rfl | he
      · change 𝐅 (bandKeyStart Cat K r (kf 0)).1 (bandKeyStart Cat K r (kf 0)).2
          (tLift 𝐨 _ (da.insNew 𝐊 n X) l)
        rw [insNew_tLift_at h hσ da n X l hv hd hp hn hL.1]
        simpa using hnew 0 (by simp)
      · obtain ⟨e₀,he₀,rfl⟩ := List.mem_map.mp he
        rw [crossEntry_insPos_lift (r := r) hσ hd hc hs he₀ hL.1 n l]
        exact hold e₀ he₀ hne
    · intro j hj
      rw [insCup_mid_lift hσ hp hn X l]
      simpa only [List.take_succ_cons, List.flatten_cons, List.map_append, wordPerm_append, mul_assoc]
        using hnew (j + 1) (by simpa using hj)

end

set_option maxHeartbeats 1000000 in
/-- New entries start at the consecutive offsets in the cup of the original
expression. The old entries retain their lifts through the insertions. -/
theorem Record.CrossEntryAt.placeCup
    (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
    (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
    (hp : p < r.program.length)
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.placeCup p a n))
    (ih : ∀ j < i, ∀ u, WrapNodeAt Cat K r j u → 𝐈 j u) : 𝐈 i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hai, c, hc, hx⟩ := Record.xAt_placeCup hw he
  intro iT vbT lT hpos
  obtain ⟨-, -, hchild⟩ := Record.CrossEntryAt.child Cat K r leg cands T hw he .placeCup ih hpos
  rw [hx] at hpos
  change CrossEntryPartsLift Cat K r T (𝐍 i) (𝐞 i o) lT
  rw [partsAt'_eq_env Cat leg cands K r i hi, Record.wrapEs', dite_eq_left hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, Record.envParts', dite_eq_left hai, ite_eq_left hai, hc]
  rcases hda : (𝐍 a).disc with _ | da
  · constructor <;> intro _ h <;> cases h
  obtain ⟨hv,hpl,hn,hX⟩ := Record.placeCup_allowed HD hnc hS i p a n he c da hc hda
  obtain ⟨hfront,hw'⟩ := Record.placeCup_front_split HD hnc hS he hc hda
  have hd := ((Record.partsAt'_letters HD hnc hrot hS (hai.trans hi)).1 da hda).2.1
  have hl := cupBlocks_listed Cat r.program (pws_listedW Cat r.program HD.pieces.listed) p (Record.gapPlan Cat K r)
  apply CrossEntryPartsLift.discParts
  have hold := hchild.1 da hda
  rw [bandLift_compL] at hold
  refine Record.CrossEntryLift.insCups HD.pieces hσ hv hd hpl hn hX hl
    ((Record.wrapEs'_cover Cat K r leg cands a (𝐩)).1 da hda)
    ((Record.wrapEs'_size Cat K r leg cands a (𝐩)).1 da hda) hold ?_
  intro j hj
  rw [bandKeyStart_cupBlocks Cat K r wl hf ha hb hp _ _ hj]
  have hpc := hpos.compR.tens_r.tens_l
  rw [outPC_idPorts] at hpc
  have hsuffix : (Disc.front 𝐊 da).drop (discLetters Cat r.program c.1).length =
      discLetters Cat r.program c.2 := by rw [hfront,List.drop_left]
  rw [hsuffix]
  simp only [placeKf, Record.childOff,hx,compressedBase]
  refine ⟨_,_,_,_,hpc,?_⟩
  let Xs := cupBlocks Cat r.program p (Record.gapPlan Cat K r)
  have hspl : portWordAt 𝐖 (Cat.flatAddr r.program p, false) =
      (Xs.take j).flatten ++ (Xs.drop j).flatten := by
    rw [← List.flatten_append, List.take_append_drop, hw']
  rw [hspl, ← List.length_flatten, bandRow_cupDrop hσ]
  rfl

end SymPlGH.Paper.Section14Record
