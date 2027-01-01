module

public import SymPlGH.Problem.Record.RecordTokenDispatch
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# Postorder dispatch for polynomial-time stencil clients

Each fixed tag selects a program on the token's local data and
the states already produced by its children. A binary step reads
the right child first from the top of the stack.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Local Leaf Unary Binary State : Type}

/-- Programs for the leaf, unary and binary actions of a postorder record stencil. -/
structure ProgrammedRecordActions (Leaf Unary Binary : Type)
    (localBits : BitEncoding Local) (stateBits : BitEncoding State) where
  leaf : Leaf → Program (List Local) State (listBitEncoding localBits) stateBits
  unary : Unary → Program (List Local × State) State
    (prodBitEncoding (listBitEncoding localBits) stateBits) stateBits
  binary : Binary → Program (List Local × State × State) State
    (prodBitEncoding (listBitEncoding localBits) (prodBitEncoding stateBits stateBits)) stateBits

variable {localBits : BitEncoding Local} {stateBits : BitEncoding State}
variable (clients : ProgrammedRecordActions Leaf Unary Binary localBits stateBits)

namespace ProgrammedRecordActions

/-- The postorder actions given by running the programmed record actions. -/
def actions : PostorderActions Local Leaf Unary Binary State where
  leaf tag choices := (clients.leaf tag).run choices
  unary tag choices child := (clients.unary tag).run (choices, child)
  binary tag choices left right := (clients.binary tag).run (choices, left, right)

local notation "StackBits" => listBitEncoding stateBits
local notation "Choices" => listBitEncoding localBits
local notation "Payload" => prodBitEncoding StackBits Choices

variable (fallback : State)

def stackChildProgram (index : ℕ) : Program (List State) State StackBits stateBits :=
  (selectFramedListGetD stateBits fallback).comp
    ((constant StackBits natBitEncoding index).fanout (Program.identity StackBits))

@[simp] theorem stackChildProgram_run (index : ℕ) (stack : List State) :
    (stackChildProgram (stateBits := stateBits) fallback index).run stack = stack[index]?.getD fallback :=
  rfl

def replaceStackChildrenProgram (countBeforeLast : ℕ)
    (parent : Program (List State × List Local) State Payload stateBits) :
    Program (List State × List Local) (List State) Payload StackBits := by
  let old := projectFirst StackBits Choices
  let length := (lengthFramedList stateBits).comp old
  let enough := lessThan.comp ((constant Payload natBitEncoding countBeforeLast).fanout length)
  let rest := (dropPrefixFramedList stateBits (countBeforeLast + 1)).comp old
  let next := (consFramedList stateBits).comp (parent.fanout rest)
  exact (selectByBool StackBits).comp (enough.fanout (next.fanout old))

@[simp] theorem replaceStackChildrenProgram_run (countBeforeLast : ℕ)
    (parent : Program (List State × List Local) State Payload stateBits)
    (stack : List State) (choices : List Local) :
    (replaceStackChildrenProgram countBeforeLast parent).run (stack, choices) =
      if countBeforeLast < stack.length then
        parent.run (stack, choices) :: stack.drop (countBeforeLast + 1) else stack := by
  simp [replaceStackChildrenProgram]

def leafStackProgram (tag : Leaf) :
    Program (List State × List Local) (List State) Payload StackBits := by
  let leaf := (clients.leaf tag).comp (projectSecond StackBits Choices)
  exact (consFramedList stateBits).comp (leaf.fanout (projectFirst StackBits Choices))

def unaryStackProgram (tag : Unary) :
    Program (List State × List Local) (List State) Payload StackBits := by
  let stack := projectFirst StackBits Choices
  let choices := projectSecond StackBits Choices
  let child := (stackChildProgram fallback 0).comp stack
  let parent := (clients.unary tag).comp (choices.fanout child)
  exact replaceStackChildrenProgram 0 parent

def binaryStackProgram (tag : Binary) :
    Program (List State × List Local) (List State) Payload StackBits := by
  let stack := projectFirst StackBits Choices
  let choices := projectSecond StackBits Choices
  let left := (stackChildProgram fallback 1).comp stack
  let right := (stackChildProgram fallback 0).comp stack
  let parent := (clients.binary tag).comp (choices.fanout (left.fanout right))
  exact replaceStackChildrenProgram 1 parent

def stackProgramForTag : RecordStencilTag Leaf Unary Binary →
    Program (List State × List Local) (List State) Payload StackBits
  | .inl tag => clients.leafStackProgram tag
  | .inr (.inl tag) => clients.unaryStackProgram fallback tag
  | .inr (.inr tag) => clients.binaryStackProgram fallback tag

variable [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (leafBits : BitEncoding Leaf) (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

local notation "Token" => FixedRecordInstruction Local Leaf Unary Binary
local notation "TokenBits" => fixedRecordInstructionBits localBits leafBits unaryBits binaryBits

/-- Dispatch one physical token on the current encoded stack. -/
def stackStepProgram :
    Program (List State × Token) (List State) (prodBitEncoding StackBits TokenBits) StackBits := by
  let tagBits := recordStencilTagBits leafBits unaryBits binaryBits
  let input := projectSecond StackBits TokenBits
  let token := (splitRecordInstructionProgram localBits leafBits unaryBits binaryBits).comp input
  let tag := (projectFirst tagBits Choices).comp token
  let choices := (projectSecond tagBits Choices).comp token
  let stack := projectFirst StackBits TokenBits
  let dispatcher := dispatchFiniteTagProgram tagBits Payload StackBits
    (clients.stackProgramForTag fallback) (projectFirst StackBits Choices)
  exact dispatcher.comp (tag.fanout (stack.fanout choices))

/-- The stack step program applies one stack action for the token. -/
@[simp] theorem stackStepProgram_run (stack : List State) (token : Token) :
    (clients.stackStepProgram fallback leafBits unaryBits binaryBits).run (stack, token) =
      clients.actions.step stack token := by
  have dispatch :
      (clients.stackStepProgram fallback leafBits unaryBits binaryBits).run (stack, token) =
        (clients.stackProgramForTag fallback (splitRecordInstruction token).1).run
          (stack, (splitRecordInstruction token).2) := by
    simp [stackStepProgram]
  rw [dispatch]
  rcases token with ⟨tag, choices⟩ | ⟨tag, choices⟩ | ⟨tag, choices⟩
  · simp [splitRecordInstruction, stackProgramForTag, leafStackProgram, actions, PostorderActions.step]
  · cases stack <;> simp [splitRecordInstruction, stackProgramForTag, unaryStackProgram,
      actions, PostorderActions.step]
  · cases stack with
    | nil => simp [splitRecordInstruction, stackProgramForTag, binaryStackProgram, PostorderActions.step]
    | cons right rest =>
        cases rest <;> simp [splitRecordInstruction, stackProgramForTag, binaryStackProgram,
          actions, PostorderActions.step]

end ProgrammedRecordActions

end SymPlGH.Record
