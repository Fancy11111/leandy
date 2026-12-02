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
 -- do we need multiple server per app?
 -- | ServerApp (app: ℙ) (n: ℕ): Nonce
deriving DecidableEq, Repr

inductive Scheme
  | Http
  | Https
deriving DecidableEq, Repr, Inhabited
derive_parsable (Unit, Nonce) for Scheme

inductive HttpRequest
  | GET
  -- Are other methods necessary? For now not, for bulwark oauth model neither
  -- for a full browser model definitely
  --| POST (params: sorry)
  --| PUT
  --| DELETE
deriving DecidableEq, Repr, Inhabited
derive_parsable (Unit, Nonce) for HttpRequest

structure Origin where
  protocol: Scheme
  host: ℙ
deriving DecidableEq, Repr, Inhabited
derive_parsable (Unit, Nonce) for Origin

structure Uri where
  protocol: Scheme
  host: ℙ
  path: String
  -- Very unsure about how to model params
  params: List (String × String)
deriving DecidableEq, Repr, Inhabited
derive_parsable (Unit, Nonce) for Uri

structure Cookie where
  name: String
  value: 𝐵! Unit Nonce
deriving DecidableEq, Inhabited

-- does not need user or browser because that should follow from the channel
structure BrowserCall where
  corr: ℕ
  action: BrowserAction
deriving DecidableEq

inductive BrowserAction
  | PageClick (p: ℕ) (uri: Uri) (method: HttpRequest)
  | BrowserRequest (uri: Uri) (method: HttpRequest)
  -- not needed for bulwark oauth model
  -- | Ajax
deriving DecidableEq, Repr, Inhabited
derive_parsable (Unit, Nonce) for BrowserAction

structure BrowserResponse where
  corr: ℕ
  action: BrowserResponseAction
deriving DecidableEq

inductive BrowserResponseAction
  | NewPage (p: ℕ) (uri: Uri) (data: 𝐵! Unit Nonce)
deriving DecidableEq, Inhabited



instance NonceInhabited : Inhabited Nonce where default := .Nat 0
