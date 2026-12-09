import Mathlib.Data.Sigma.Order
import Leandy

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

inductive Nonce
  | Nat: ℕ → Nonce
  | Browser (user: ℙ) (b: ℕ): Nonce
  | Page (user: ℙ) (b p: ℕ): Nonce
  | Corr (n: ℕ): Nonce
  | ServerApp (app: ℙ): Nonce
  | CookieVal (app: ℙ) (user: ℙ): Nonce -- unsure
  -- also maybe needs browser?
 -- do we need multiple server per app?
 -- | ServerApp (app: ℙ) (n: ℕ): Nonce
deriving DecidableEq, Repr

instance NonceInhabited : Inhabited Nonce where default := .Nat 0

namespace Events
  def browser_compromised (a: ℙ) (br: ℕ) : TraceEvent Unit Nonce := .Event ⟨"browser_compromised", [!(); .nonce (.Browser a br)]⟩
  def page_compromised (a: ℙ) (br p: ℕ) : TraceEvent Unit Nonce := .Event ⟨"page_compromised", [!(); .nonce (.Page a br p )]⟩
  def sent_request (a: ℙ) (i: ℕ) (corr: 𝐵! Unit Nonce) : TraceEvent Unit Nonce := .Event ⟨"sent_request", [!(); corr, .nonce (.Browser a i)]⟩
  -- TODO:

  -- TODO
  @[aesop (rule_sets := [protocol]) norm]
  def event_preds (_ : LabelingEnv Unit Nonce) (e: Event Unit Nonce) (tr : 𝑇 Unit Nonce) : Prop :=
    match e.tag with
    | _ => true
end Events


def Γ : LabelingEnv Unit Nonce := LabelingEnv.from_singles fun
  | .Browser u b => 𝓟 u ⊔ (Label.releasable (𝓟 u) 𝓟ub (Events.browser_compromised u b))
  | .Page u b p => 𝓟 u ⊔ (Label.releasable (𝓟 u) 𝓟ub (Events.browser_compromised u b)) ⊔ (Label.releasable (𝓟 u) 𝓟ub (Events.page_compromised u b p))
  | .ServerApp a => 𝓟 a
  | .CookieVal a u => 𝓟 a ⊔ 𝓟 u -- maybe needs browser as possible leak aswell?
  | _ => 𝓟ub


namespace Nonce
  private def _B : Fin 6 → Type
    | 0 => ℕ | 1 => ℙ × ℕ | 2 => ℙ × ℕ × ℕ | 3 => ℕ | 4 => ℙ | 5 => ℙ × ℙ
  private def transform : Nonce → Sigma _B
    | .Nat n => ⟨0, n⟩ | .Browser u b => ⟨1, ⟨u, b⟩⟩ | .Page u b p => ⟨2, ⟨u, ⟨b, p⟩⟩⟩
    | .Corr n => ⟨3, n⟩ | .ServerApp a => ⟨4, a⟩ | .CookieVal a u => ⟨5, ⟨a, u⟩⟩
  instance : LinearOrder Nonce := by
    aapply @LinearOrder.lift' _ _ ?_ transform
    unfold transform; rintro x y h
    cases x <;> cases y <;> cases h <;> trivial
    aapply @Sigma.Lex.linearOrder _ _ _ ?_
    intro i; unfold _B; split <;> exact inferInstance
end Nonce

-- inductive and parsable does not play well together
inductive Scheme
  | Http
  | Https
deriving DecidableEq, Repr, Inhabited
derive_parsable (Unit, Nonce) for Scheme

-- inductive HttpRequest
--   | GET
--   -- Are other methods necessary? For now not, for bulwark oauth model neither
--   -- for a full browser model definitely
--   --| POST (params: sorry)
--   --| PUT
--   --| DELETE
-- deriving DecidableEq, Repr, Inhabited
-- derive_parsable (Unit, Nonce) for HttpRequest

structure Origin where
  protocol: Scheme
  host: ℙ
deriving DecidableEq, Repr, Inhabited
derive_parsable (Unit, Nonce) for Origin

parsable structure Uri using Unit Nonce with discriminant uri_disc := "uri" where
  protocol: String, -- unsure
  -- protocol: Scheme, -- unsure
  host: ℙ,
  path: String,
  -- Very unsure about how to model params
  params: Option (𝐵! Unit Nonce)

parsable structure Cookie using Unit Nonce where
  name: String,
  domain: String,
  -- maybe domain as principal like in
  -- origin: ℙ,
  path: String,
  -- Dont know how to encode secure
  -- secure: Bool,
  value: 𝐵! Unit Nonce

-- == user -> browser ==

parsable structure PageClick using Unit Nonce with discriminant page_click_disc := "page-click" where
  corr : 𝐵! Unit Nonce,
  p    : 𝐵! Unit Nonce,
  uri  : Uri,
  method : String

parsable structure BrowserRequest using Unit Nonce with discriminant browser_request_disc := "browser-request" where
  corr : 𝐵! Unit Nonce,
  uri  : Uri,
  method : String


parsable structure NewPage using Unit Nonce with discriminant new_page_disc := "new-page" where
  corr : 𝐵! Unit Nonce,
  p    : 𝐵! Unit Nonce,
  uri  : Uri,
  data : 𝐵! Unit Nonce


-- browser <-> server

parsable structure HttpRequest using Unit Nonce with discriminant http_request_disc := "http-request" where
  corr : 𝐵! Unit Nonce,
  p    : 𝐵! Unit Nonce,
  method : String,
  uri  : Uri,
  data : Option (𝐵! Unit Nonce)

parsable structure HttpResponse using Unit Nonce with discriminant http_response_disc := "http-response" where
  corr : 𝐵! Unit Nonce,
  p    : 𝐵! Unit Nonce,
  status : ℕ,
  data : Option (𝐵! Unit Nonce),
  cookies : List Cookie


-- server <-> app


-- state
section state

parsable structure PendingCall using Unit Nonce where
  corr   : 𝐵! Unit Nonce,
  page   : 𝐵! Unit Nonce,
  uri    : Uri,
  method : String

parsable structure Session using Unit Nonce where
  cookie : 𝐵! Unit Nonce,
  user   : ℙ

parsable structure UserState using Unit Nonce where
  pending : Option (PendingCall)

parsable structure BrowserState using Unit Nonce where
  pending : Option (PendingCall)

parsable structure ServerState using Unit Nonce where
  pending : Option (PendingCall)

parsable structure AppState using Unit Nonce where
  pending : Option (PendingCall)

inductive State
  | User    (u : ℙ) (s : UserState)
  | Browser (u : ℙ) (b : ℕ) (s : BrowserState)
  | Server  (a : ℙ) (s : ServerState)
  | App     (a : ℙ) (s : AppState)
  | Null
deriving Repr, DecidableEq
derive_parsable (Unit, Nonce) for State

instance : Inhabited State where default := .Null

-- TODO
@[simp, aesop (rule_sets := [protocol]) norm]
instance instHasValid: Crypto.HasValid Unit Nonce State where
  valid Γ | _, _ => True

  valid_monotone Γ := by
    sorry

@[simp, aesop (rule_sets := [protocol]) norm]
instance instUserPreds : Crypto.UserPreds Unit Nonce where
  u_state := State
  u_valid_event := Events.event_preds
  u_valid_event_monotone Γ := sorry
end state

@[simp, aesop (rule_sets := [protocol]) norm]
instance : Inhabited (Crypto.UserPreds.u_state Unit Nonce) := ⟨.Null⟩


section protocol
open Parsing.Parsable
def user_init (u: ℙ) : exchange Unit Nonce := λ n _ _ _ st ↦ Atom.fromOption do
  let .Null := st | return default
  --let request := (BrowserRequest.mk  ("login") { protocol := "https", host := u, path := "/", params := none, data := none } "GET")
  let request := serialize (BrowserRequest.mk (⟨.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩) { protocol := "https", host := u, path := "/", params := none } "GET")
  return {
      message := .fail,
      chan := .Browser u n,
      priv_message := request,
      state := .Null,
      events := [Events.sent_request u n ( ⟨.nonce (Nonce.Corr n), BytesEq.nonce_fail _⟩)]
    }

def browser_forward (u: ℙ) (b: ℕ) : exchange Unit Nonce := λ _ _ chanIn privInput st ↦ Atom.fromOption do
  if chanIn = .Browser u b then
    let request := do_parse privInput as BrowserRequest
    match request with
    | some r =>
      let corr := r.corr
      let uri := r.uri
      let method := r.method
      let http_request := serialize (HttpRequest.mk corr ⟨.princ u, by simp⟩ method uri none)
      let state := State.Browser u b { pending := some (PendingCall.mk corr ⟨.princ u, by simp⟩ uri method) }
      return {
        message := http_request,
        state := state,
        events := []
      }
    | none => return default
  else return default
end protocol
